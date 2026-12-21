//! Proof assistance for EF01. The receiver owns both the ABI and table.
//!
//! A certificate supplies the byte representation of each state. It carries
//! no authority. Verification recomputes every step on the exact inputs.
//! No operating system, native execution or dynamic allocation is required.
mod native;
pub mod observe;
mod search;
pub mod stream;
mod table;

pub use search::prove;
pub use table::Table;

pub const MAX_IMAGE: usize = 154;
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
    abi: Abi,
    image: &'a [u8],
    table: &'a [u8],
    map: &'a [u8],
}

impl<'a> Checked<'a> {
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
    let spec = Table::parse(table)?;
    let map = representation(abi, spec.states(), proof)?;
    let code = native::body(abi, image)?;
    for (s, &seed) in map.iter().enumerate() {
        let state = s as u8;
        let claimed = spec.row(state).ok_or(Error::Table)?;
        let computed = native::row(code, seed)?;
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
        abi,
        image,
        table,
        map,
    })
}
