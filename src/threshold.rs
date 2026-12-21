//! Whole-function threshold rules for two integer calling conventions.
//! The caller supplies the contract. No code is loaded, executed or patched.

/// Only argument placement is selected here. Neither option checks the caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Abi {
    /// Unsigned argument in EDI.
    SystemV,
    /// Unsigned argument in ECX.
    Win64,
}

/// One complete derivation. A byte is short only when it sign-extends to the
/// intended u32. The borrow-negate spelling reads the same old EAX twice.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rule {
    Below,
    Inclusive,
    BorrowNegate,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Failure {
    /// No exact shape under either convention.
    Outside,
    /// The bytes use a different argument register. Even a constant function
    /// may get this verdict, so it carries no claimed arithmetic witness.
    WrongConvention { found: Abi },
    Mismatch {
        x: u32,
        actual: bool,
        expected: bool,
    },
}

/// A completed proof belongs to one convention and one bound. It borrows the original
/// source unchanged. It grants no authority to execute or reload a file.
#[derive(Debug)]
pub struct Proof<'a> {
    source: &'a [u8],
    abi: Abi,
    bound: u32,
    rule: Rule,
}

impl<'a> Proof<'a> {
    pub fn abi(&self) -> Abi {
        self.abi
    }
    pub fn limit(&self) -> u32 {
        self.bound
    }
    pub fn source(&self) -> &'a [u8] {
        self.source
    }
    pub fn rule(&self) -> Rule {
        self.rule
    }
}

const ZERO: [u8; 2] = [0x31, 0xc0];
const BELOW: [u8; 4] = [0x0f, 0x92, 0xc0, 0xc3];
const INCLUSIVE: [u8; 4] = [0x0f, 0x96, 0xc0, 0xc3];
const BORROW: [u8; 5] = [0x19, 0xc0, 0xf7, 0xd8, 0xc3];

/// Work backwards from the requested predicate to all possible spellings.
/// For the strict rules, k = u32::MAX would require an unrepresentable operand.
/// The visitor receives temporary bytes. They are never executed or installed.
pub fn alternatives(abi: Abi, k: u32, mut visit: impl FnMut(Rule, &[u8])) {
    let mut buf = [0u8; 12];
    for (rule, n, prefix, suffix) in [
        (Rule::Inclusive, Some(k), &ZERO[..], &INCLUSIVE[..]),
        (Rule::Below, k.checked_add(1), &ZERO[..], &BELOW[..]),
        (Rule::BorrowNegate, k.checked_add(1), &[][..], &BORROW[..]),
    ] {
        let Some(n) = n else { continue };
        let at = prefix.len();
        buf[..at].copy_from_slice(prefix);
        for w in [1, 4] {
            if w == 1 && n > 127 && n < 0xffff_ff80 {
                continue;
            }
            let end = at + 2 + w;
            buf[at] = if w == 1 { 0x83 } else { 0x81 };
            buf[at + 1] = match abi {
                Abi::SystemV => 0xff,
                Abi::Win64 => 0xf9,
            };
            buf[at + 2..end].copy_from_slice(&n.to_le_bytes()[..w]);
            buf[end..end + suffix.len()].copy_from_slice(suffix);
            visit(rule, &buf[..end + suffix.len()]);
        }
    }
}

/// Derive the exclusive cutoff independently from the selected bytes.
/// Structural rules consume the entire source, including the final return.
fn infer(code: &[u8]) -> Option<(Abi, Rule, u64)> {
    let (rule, cmp) = if let Some(c) = code.strip_suffix(&[0x19, 0xc0, 0xf7, 0xd8, 0xc3]) {
        (Rule::BorrowNegate, c)
    } else {
        let c = code.strip_prefix(&[0x31, 0xc0])?;
        if let Some(c) = c.strip_suffix(&[0x0f, 0x92, 0xc0, 0xc3]) {
            (Rule::Below, c)
        } else {
            (Rule::Inclusive, c.strip_suffix(&[0x0f, 0x96, 0xc0, 0xc3])?)
        }
    };
    let (modrm, n) = match *cmp {
        [0x83, r, b] => (r, i32::from(b as i8) as u32),
        [0x81, r, lo, x, y, hi] => (r, u32::from_le_bytes([lo, x, y, hi])),
        _ => return None,
    };
    let abi = match modrm {
        0xff => Abi::SystemV,
        0xf9 => Abi::Win64,
        _ => return None,
    };
    Some((abi, rule, u64::from(n) + u64::from(rule == Rule::Inclusive)))
}

/// Check every byte against a derived rule AND require a full inverse
/// construction. Fail closed if the two directions disagree on success.
/// A mismatch supplies the smallest input distinguishing the two predicates.
pub fn prove(abi: Abi, limit: u32, code: &[u8]) -> Result<Proof<'_>, Failure> {
    let (found, rule, got) = infer(code).ok_or(Failure::Outside)?;
    if found != abi {
        return Err(Failure::WrongConvention { found });
    }
    let need = u64::from(limit) + 1;
    if got != need {
        // Both cutoffs are at most 2^32. Their minimum is strictly smaller.
        let x = got.min(need);
        return Err(Failure::Mismatch {
            x: x as u32,
            actual: x < got,
            expected: x < need,
        });
    }
    let mut found = 0;
    alternatives(abi, limit, |r, bytes| {
        if r == rule && bytes == code {
            found += 1;
        }
    });
    if found != 1 {
        return Err(Failure::Outside);
    }
    Ok(Proof {
        source: code,
        abi,
        bound: limit,
        rule,
    })
}
