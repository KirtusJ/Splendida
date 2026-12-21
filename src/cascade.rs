//! FC01 verifies a quotient of a synchronous pair of byte transducers.
//! Three independent FT01 sources, one target and an untrusted finite map.
//! Neither search nor a native instruction set is required by this checker.
//!
//! Successful representation of the target alone cannot supply a pair map.
//!
//! ```compile_fail,E0308
//! use splendida::{cascade::Bound,fold::Checked};
//! fn resolve(_: &Bound<'_>) {}
//! fn attempt(native: &Checked<'_>) { resolve(native); }
//! ```
use crate::fold::{self, Table, Transition};

pub const MAX_PAIRS: usize = 256;
pub const MAX_PROOF: usize = 7 + MAX_PAIRS;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Table,
    Modes,
    Capacity,
    Format,
    Initial,
    OutOfRange,
    Uncovered(u8),
    Disagreement {
        left: u8,
        right: u8,
        byte: u8,
        expected: Transition,
        observed: Transition,
    },
    Target,
}

/// The output of `left` on byte x determines which right table consumes
/// x at the current right state. Both right modes share a state alphabet.
#[derive(Clone, Copy, Debug)]
pub struct Inputs<'a> {
    pub left: &'a [u8],
    pub clear: &'a [u8],
    pub raised: &'a [u8],
}

/// A checked statement about the exact five retained byte slices.
/// Several pairs may name the same output class. All classes have preimages.
#[derive(Debug)]
pub struct Quotient<'a> {
    inputs: Inputs<'a>,
    target: &'a [u8],
    proof: &'a [u8],
    width: usize,
    height: usize,
}

impl<'a> Quotient<'a> {
    pub fn inputs(&self) -> Inputs<'a> {
        self.inputs
    }
    pub fn target(&self) -> &'a [u8] {
        self.target
    }
    pub fn proof(&self) -> &'a [u8] {
        self.proof
    }
    pub fn class(&self, left: u8, right: u8) -> Option<u8> {
        let (i, j) = (usize::from(left), usize::from(right));
        if i >= self.height || j >= self.width {
            return None;
        }
        self.proof.get(7 + i * self.width + j).copied()
    }
    pub fn pairs(&self, class: u8) -> impl Iterator<Item = (u8, u8)> + '_ {
        self.proof[7..]
            .iter()
            .enumerate()
            .filter_map(move |(i, &k)| {
                (k == class).then_some(((i / self.width) as u8, (i % self.width) as u8))
            })
    }
    /// Equal counts, state counts, or matching table lengths do not suffice.
    pub fn bind<'s>(&'s self, checked: &'s fold::Checked<'s>) -> Result<Bound<'s>, Error> {
        if self.target != checked.table() {
            return Err(Error::Target);
        }
        Ok(Bound {
            quotient: self,
            native: checked,
        })
    }
}

/// A checked pair map composed with one checked native representation.
/// This authorizes no dispatch. Code identity and safe calls belong to a loader.
#[derive(Debug)]
pub struct Bound<'a> {
    quotient: &'a Quotient<'a>,
    native: &'a fold::Checked<'a>,
}
impl<'a> Bound<'a> {
    pub fn quotient(&self) -> &'a Quotient<'a> {
        self.quotient
    }
    pub fn native(&self) -> &'a fold::Checked<'a> {
        self.native
    }
    pub fn seed(&self, left: u8, right: u8) -> Option<u8> {
        self.native.encode(self.quotient.class(left, right)?)
    }
    /// Return a pair only when the entire permitted domain has a unique preimage.
    pub fn unique_pair(&self, seed: u8) -> Option<(u8, u8)> {
        let mut choices = self.quotient.pairs(self.native.decode(seed)?);
        let first = choices.next()?;
        if choices.next().is_some() {
            None
        } else {
            Some(first)
        }
    }
}

/// All products, including pairs unreachable from reset, must commute.
/// At most 65,536 step comparisons. No heap allocation.
pub fn check<'a>(
    sources: Inputs<'a>,
    target: &'a [u8],
    proof: &'a [u8],
) -> Result<Quotient<'a>, Error> {
    let parse = |p| Table::parse(p).map_err(|_| Error::Table);
    let left = parse(sources.left)?;
    let clear = parse(sources.clear)?;
    let raised = parse(sources.raised)?;
    let result = parse(target)?;
    let (m, n, k) = (left.states(), clear.states(), result.states());
    if raised.states() != n {
        return Err(Error::Modes);
    }
    if m.checked_mul(n).is_none_or(|p| p > MAX_PAIRS) {
        return Err(Error::Capacity);
    }
    let [b'F', b'C', b'0', b'1', h, w, c, map @ ..] = proof else {
        return Err(Error::Format);
    };
    if (
        usize::from(*h) + 1,
        usize::from(*w) + 1,
        usize::from(*c) + 1,
    ) != (m, n, k)
        || map.len() != m * n
    {
        return Err(Error::Format);
    }
    if map[0] != 0 {
        return Err(Error::Initial);
    }
    let mut seen = [false; MAX_PAIRS];
    for &v in map {
        if usize::from(v) >= k {
            return Err(Error::OutOfRange);
        }
        seen[v as usize] = true;
    }
    if let Some(i) = seen[..k].iter().position(|&x| !x) {
        return Err(Error::Uncovered(i as u8));
    }
    for i in 0..m {
        for j in 0..n {
            let class = map[i * n + j];
            for byte in 0..=255 {
                let a = left.step(i as u8, byte).ok_or(Error::Table)?;
                let b = if a.event { &raised } else { &clear }
                    .step(j as u8, byte)
                    .ok_or(Error::Table)?;
                let next = map[usize::from(a.next) * n + usize::from(b.next)];
                let expected = Transition {
                    next,
                    event: b.event,
                };
                let observed = result.step(class, byte).ok_or(Error::Table)?;
                if expected != observed {
                    return Err(Error::Disagreement {
                        left: i as u8,
                        right: j as u8,
                        byte,
                        expected,
                        observed,
                    });
                }
            }
        }
    }
    Ok(Quotient {
        inputs: sources,
        target,
        proof,
        width: n,
        height: m,
    })
}
