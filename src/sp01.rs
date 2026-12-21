//! SP01 is permanently bound to the System V argument register.
//! Other parameter placements never become successful SP01 requests.
pub use crate::threshold::Rule;
use crate::threshold::{self, Abi};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Failure {
    Outside,
    Mismatch {
        x: u32,
        actual: bool,
        expected: bool,
    },
}

/// A distinct type prevents a proof for another convention entering SP01.
#[derive(Debug)]
pub struct Proof<'a>(threshold::Proof<'a>);

impl<'a> Proof<'a> {
    pub fn limit(&self) -> u32 {
        self.0.limit()
    }
    pub fn source(&self) -> &'a [u8] {
        self.0.source()
    }
    pub fn rule(&self) -> Rule {
        self.0.rule()
    }
}

/// Visit the complete set of SP01 solutions for the requested limit.
pub fn alternatives(k: u32, visit: impl FnMut(Rule, &[u8])) {
    threshold::alternatives(Abi::SystemV, k, visit)
}

/// Keep the SP01 distinction between an arithmetic witness and other bytes.
pub fn prove(limit: u32, code: &[u8]) -> Result<Proof<'_>, Failure> {
    use threshold::Failure as Why;
    match threshold::prove(Abi::SystemV, limit, code) {
        Ok(proof) => Ok(Proof(proof)),
        Err(Why::Mismatch {
            x,
            actual,
            expected,
        }) => Err(Failure::Mismatch {
            x,
            actual,
            expected,
        }),
        Err(Why::WrongConvention { .. } | Why::Outside) => Err(Failure::Outside),
    }
}

pub fn review(input: &[u8]) -> Result<Proof<'_>, Failure> {
    match *input {
        [b'S', b'P', b'0', b'1', a, b, c, d, ref code @ ..] => {
            prove(u32::from_le_bytes([a, b, c, d]), code)
        }
        _ => Err(Failure::Outside),
    }
}
