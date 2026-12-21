//! Independent row interpreter for EF01 and opt-in ER01. Decode from the supplied bytes for
//! each state. Compute all 256 columns together. Every invocation also checks
//! the static obligations, including reads that happen to give constant results.
//!
//! The scope here is a small mathematical instruction model. This is not a
//! generic instruction decoder, verifier of call sites or executable loader.

pub(super) mod er;
use super::{Abi, Error, Transition};

const ZERO: [u8; 256] = [0; 256];
const NO: Error = Error::Code;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Range {
    Dead,
    Bit,
    Byte,
}

struct Registers {
    // Physical lane numbers. Index 1 belongs to the traversal.
    v: [[u8; 256]; 4],
    range: [Range; 4],
}

impl Registers {
    fn at(seed: u8) -> Self {
        use Range::*;
        Self {
            v: [core::array::from_fn(|n| n as u8), ZERO, [seed; 256], ZERO],
            range: [Byte, Dead, Byte, Dead],
        }
    }
    fn read(&self, x: usize) -> Result<Range, Error> {
        match self.range[x] {
            Range::Dead => Err(NO),
            r => Ok(r),
        }
    }
}

// An r/m byte must be register-direct, and the r/m field cannot
// be the index lane. For group opcodes only, the reg field is a digit.
fn fields(m: u8) -> Result<(usize, usize), Error> {
    let x = usize::from(m % 8);
    if m < 192 || !matches!(x, 0 | 2 | 3) {
        return Err(NO);
    }
    Ok((x, usize::from((m / 8) % 8)))
}

#[derive(Clone, Copy)]
enum Right {
    Reg(usize),
    Imm(u8),
}

impl Right {
    fn values(self, r: &Registers) -> Result<([u8; 256], Range), Error> {
        match self {
            Self::Imm(k) => Ok(([k; 256], if k < 2 { Range::Bit } else { Range::Byte })),
            Self::Reg(y) if matches!(y, 0 | 2 | 3) => Ok((r.v[y], r.read(y)?)),
            _ => Err(NO),
        }
    }
}

/// Split the unique load and loop guards from the body. The entry prefix
/// consumes all unused high bits by restricting the operands to their widths.
pub(super) fn body(abi: Abi, image: &[u8]) -> Result<&[u8], Error> {
    let entry = match abi {
        Abi::Windows => image.strip_prefix(&[0x45, 0x0f, 0xb6, 0xd0]),
        Abi::SystemV => image.strip_prefix(&[0x48, 0x89, 0xf9, 0x44, 0x0f, 0xb6, 0xd2, 0x89, 0xf2]),
    }
    .ok_or(NO)?;
    let [0x31, 0xc0, 0x45, 0x31, 0xc9, 0x41, 0x39, 0xd1, 0x73, f, 0x46, 0x0f, 0xb6, 0x04, 0x09, ops @ .., 0x41, 0xff, 0xc1, 0x41, 0x39, 0xd1, 0x72, b, 0x49, 0xc1, 0xe2, 0x20, 0x4c, 0x09, 0xd0, 0xc3] =
        entry
    else {
        return Err(NO);
    };
    if !(6..=114).contains(&ops.len())
        || usize::from(*f) != ops.len() + 13
        || u16::from(*b) + u16::from(*f) != 256
    {
        return Err(NO);
    }
    Ok(ops)
}

pub(super) fn row(code: &[u8], seed: u8) -> Result<[Transition; 256], Error> {
    evaluate::<false>(code, seed)
}

pub(super) fn evaluate<const EXTENDED: bool>(
    code: &[u8],
    seed: u8,
) -> Result<[Transition; 256], Error> {
    decoded::<EXTENDED>(code, seed).map(|r| r.0)
}

/// Export an instruction boundary from the same decoder that checked the
/// event. Neither literal bytes nor example executions locate the insertion.
pub(super) fn emission(code: &[u8]) -> Result<usize, Error> {
    decoded::<false>(code, 0).map(|r| r.1)
}

fn decoded<const EXTENDED: bool>(
    mut code: &[u8],
    seed: u8,
) -> Result<([Transition; 256], usize), Error> {
    let total = code.len();
    use Range::{Bit, Byte};
    let mut r = Registers::at(seed);
    let mut event = None;
    while code.len() >= 3 {
        if EXTENDED && er::extend(&mut code, &mut r)? {
            continue;
        }
        let [prefix, op, m, tail @ ..] = code else {
            return Err(NO);
        };
        let (x, g) = fields(*m)?;
        code = tail;
        match (*prefix, *op) {
            (0x44, 0x01) if x == 0 && matches!(g, 0 | 2 | 3) && event.is_none() => {
                if r.read(g)? != Bit {
                    return Err(NO);
                }
                let bits = r.v[g];
                if bits.iter().any(|&b| b > 1) {
                    return Err(NO);
                }
                event = Some((bits, total - code.len() - 3));
            }
            (0x45, 0x89) => {
                let (values, kind) = Right::Reg(g).values(&r)?;
                r.v[x] = values;
                r.range[x] = kind;
            }
            (0x41, 0xf6) if g == 3 => {
                r.read(x)?;
                r.v[x] = r.v[x].map(u8::wrapping_neg);
                r.range[x] = Byte;
            }
            (0x45, 0x09 | 0x21 | 0x31 | 0x39) | (0x41, 0x80) => {
                let (digit, source) = if *prefix == 0x45 {
                    (usize::from(*op / 8), Right::Reg(g))
                } else {
                    let (&k, rest) = code.split_first().ok_or(NO)?;
                    code = rest;
                    (g, Right::Imm(k))
                };
                let left = r.read(x)?;
                let (b, right) = source.values(&r)?;
                // Snapshot both sources before a possible overwrite.
                let a = r.v[x];
                let both = left == Bit && right == Bit;
                match digit {
                    1 | 4 | 6 => {
                        let small = match digit {
                            1 => both,
                            4 => left == Bit || right == Bit,
                            _ => both || matches!(source, Right::Reg(y) if x==y),
                        };
                        r.range[x] = if small { Bit } else { Byte };
                        for i in 0..256 {
                            r.v[x][i] = match digit {
                                1 => a[i] | b[i],
                                4 => a[i] & b[i],
                                _ => a[i] ^ b[i],
                            };
                        }
                    }
                    7 => {
                        let [0x41, 0x0f, cc @ 0x92..=0x97, d, rest @ ..] = code else {
                            return Err(NO);
                        };
                        let (z, zero) = fields(*d)?;
                        if zero != 0 {
                            return Err(NO);
                        }
                        r.read(z)?;
                        code = rest;
                        for i in 0..256 {
                            // CMP sets borrow and zero in unsigned arithmetic.
                            let (diff, borrow) = a[i].overflowing_sub(b[i]);
                            let zero = diff == 0;
                            let bit = match *cc {
                                0x92 => borrow,
                                0x93 => !borrow,
                                0x94 => zero,
                                0x95 => !zero,
                                0x96 => borrow || zero,
                                _ => !borrow && !zero,
                            };
                            r.v[z][i] = u8::from(bit);
                        }
                        r.range[z] = Bit;
                    }
                    _ => return Err(NO),
                }
            }
            _ => return Err(NO),
        }
    }
    if !code.is_empty() {
        return Err(NO);
    }
    let (emitted, site) = event.ok_or(NO)?;
    Ok((
        core::array::from_fn(|i| Transition {
            next: r.v[2][i],
            event: emitted[i] == 1,
        }),
        site,
    ))
}
