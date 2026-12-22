//! Proof assistance for EF01 and explicitly selected ER01. The receiver owns both the ABI and table.
//!
//! A certificate supplies the byte representation of each state. It carries
//! no authority. Verification recomputes every step on the exact inputs.
//! No operating system, native execution or dynamic allocation is required.
pub mod additive;
pub mod circuit;
pub mod first_fault;
mod native;
pub mod observe;
pub mod parity;
mod retained;
pub mod runs;
pub mod scatter;
pub mod seams;
mod search;
pub mod stream;
mod table;

pub use retained::Retained;
#[cfg(feature = "shared")]
pub use retained::SharedCode;
pub use search::{prove, prove_profile};
pub use table::Table;

/// Bound for the default EF01 checker.
pub const MAX_IMAGE: usize = 154;
pub const MAX_REGISTER_IMAGE: usize = 234;

/// The caller selects a grammar up front. No fallback after a failed check.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Profile {
    Ef01,
    Er01,
}

impl Profile {
    pub fn image_bound(self) -> usize {
        match self {
            Self::Ef01 => MAX_IMAGE,
            Self::Er01 => MAX_REGISTER_IMAGE,
        }
    }
    fn body(self, abi: Abi, image: &[u8]) -> Result<&[u8], Error> {
        if image.len() > self.image_bound() {
            return Err(Error::Code);
        }
        match self {
            Self::Ef01 => native::body(abi, image),
            Self::Er01 => native::er::body(abi, image),
        }
    }
    fn row(self, code: &[u8], seed: u8) -> Result<[Transition; 256], Error> {
        match self {
            Self::Ef01 => native::row(code, seed),
            Self::Er01 => native::evaluate::<true>(code, seed),
        }
    }
}
pub const MAX_TABLE: usize = 5 + 3 * 256 * 256;
pub const MAX_CERTIFICATE: usize = 6 + 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Abi {
    SystemV = 1,
    Windows = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transition {
    pub next: u8,
    pub event: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Table,
    Code,
    Certificate,
    /// The expected and observed successors are both concrete bytes.
    Step {
        state: u8,
        byte: u8,
        expected: Transition,
        actual: Transition,
    },
    /// Search cannot represent two distinct states with the same byte.
    Collision {
        state: u8,
        byte: u8,
        next: u8,
        representative: u8,
    },
    /// The zero state does not reach every abstract state.
    Unreached(u8),
    /// Search failed before assigning a representative for the next state.
    Event {
        state: u8,
        byte: u8,
        expected: bool,
        actual: bool,
    },
}

/// A proposed map. Only checking against the exact intended inputs establishes
/// the claim. It is safe to distribute this as untrusted, inert data.
#[derive(Debug, Clone)]
pub struct Certificate {
    bytes: [u8; MAX_CERTIFICATE],
    len: usize,
}

impl Certificate {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// Returned only after checking. Keep these borrows together to avoid using
/// success for a different ABI, program, table or map.
#[derive(Debug)]
pub struct Checked<'a> {
    profile: Profile,
    abi: Abi,
    image: &'a [u8],
    table: &'a [u8],
    map: &'a [u8],
}

impl<'a> Checked<'a> {
    pub fn profile(&self) -> Profile {
        self.profile
    }
    pub fn abi(&self) -> Abi {
        self.abi
    }
    pub fn image(&self) -> &'a [u8] {
        self.image
    }
    pub fn table(&self) -> &'a [u8] {
        self.table
    }
    pub fn encode(&self, state: u8) -> Option<u8> {
        self.map.get(usize::from(state)).copied()
    }
    pub fn decode(&self, representative: u8) -> Option<u8> {
        self.map
            .iter()
            .position(|&x| x == representative)
            .map(|i| i as u8)
    }
}

fn representation(abi: Abi, states: usize, proof: &[u8]) -> Result<&[u8], Error> {
    let [b'S', b'F', b'0', b'1', calling, max, map @ ..] = proof else {
        return Err(Error::Certificate);
    };
    if *calling != abi as u8
        || usize::from(*max) + 1 != states
        || map.len() != states
        || map.first() != Some(&0)
    {
        return Err(Error::Certificate);
    }
    let mut seen = [false; 256];
    for &s in map {
        if core::mem::replace(&mut seen[usize::from(s)], true) {
            return Err(Error::Certificate);
        }
    }
    Ok(map)
}

/// Validate every row, including any states unreachable from zero.
/// Search is not part of this decision. Errors do not authorize execution.
pub fn check<'a>(
    abi: Abi,
    image: &'a [u8],
    table: &'a [u8],
    proof: &'a [u8],
) -> Result<Checked<'a>, Error> {
    check_profile(Profile::Ef01, abi, image, table, proof)
}

/// Verify an exact byte image and all table rows under one chosen profile.
pub fn check_profile<'a>(
    profile: Profile,
    abi: Abi,
    image: &'a [u8],
    table: &'a [u8],
    proof: &'a [u8],
) -> Result<Checked<'a>, Error> {
    let spec = Table::parse(table)?;
    let map = representation(abi, spec.states(), proof)?;
    let code = profile.body(abi, image)?;
    for (s, &seed) in map.iter().enumerate() {
        let state = s as u8;
        let claimed = spec.row(state).ok_or(Error::Table)?;
        let computed = profile.row(code, seed)?;
        for (i, (tr, actual)) in claimed.into_iter().zip(computed).enumerate() {
            let expected = Transition {
                next: map[usize::from(tr.next)],
                event: tr.event,
            };
            if actual != expected {
                return Err(Error::Step {
                    state,
                    byte: i as u8,
                    expected,
                    actual,
                });
            }
        }
    }
    Ok(Checked {
        profile,
        abi,
        image,
        table,
        map,
    })
}
