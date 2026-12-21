//! Lower bounds on retained state for exact counters with feedback.
//!
//! A checked witness has a different type from the proposed search output.
//! Checks refer to FT01 semantics. No machine program or loader is needed.
//!
//! ```compile_fail,E0308
//! use splendida::states::{Certificate, LowerBound};
//! fn accept(_: LowerBound<'_>) {}
//! fn publish(x: Certificate) { accept(x); }
//! ```
//!
//! ```compile_fail,E0308
//! use splendida::states::{LowerBound, ExactMinimum};
//! fn deploy(_: ExactMinimum<'_>) {}
//! fn use_lower(x: LowerBound<'_>) { deploy(x); }
//! ```

use crate::fold::Table;
mod search;
pub use search::prove;

pub const LIMIT: usize = 16;
pub const MAX_EVIDENCE: usize = 7 + LIMIT * LIMIT + (LIMIT - 1) * (LIMIT + 1);

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Error {
    Table,
    Malformed,
    SearchScope,
    UnequalCount { index: u8 },
    Collision { first: u8, second: u8 },
    Insufficient { proved: u8, required: u8 },
    InvalidMinimum,
    Inconsistent,
}

/// Bounded, inert output from the untrusted search. Verify before use.
#[derive(Debug)]
pub struct Certificate {
    buf: [u8; MAX_EVIDENCE],
    length: usize,
}

impl Certificate {
    pub fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.length]
    }
}

/// Evidence for at least this many distinct control states. Assumes the
/// offset and reported count, together with control, determine continuation.
#[derive(Debug, Clone, Copy)]
pub struct LowerBound<'a> {
    table: &'a [u8],
    certificate: &'a [u8],
    bound: u8,
    width: u8,
    events: u8,
}

/// The policy itself matches the proved lower bound. Other implementations
/// can be optimal even when this test is inconclusive.
#[derive(Debug, Clone, Copy)]
pub struct ExactMinimum<'a>(LowerBound<'a>);

impl<'a> ExactMinimum<'a> {
    pub fn count(&self) -> u8 {
        self.0.bound
    }
    pub fn evidence(&self) -> LowerBound<'a> {
        self.0
    }
}

impl<'a> LowerBound<'a> {
    pub fn table(&self) -> &'a [u8] {
        self.table
    }
    pub fn certificate(&self) -> &'a [u8] {
        self.certificate
    }
    pub fn verified_lower_bound(&self) -> u8 {
        self.bound
    }
    /// The parsed table uses one byte for its state count minus one.
    pub fn policy_upper_bound(&self) -> usize {
        usize::from(self.table[4]) + 1
    }
    pub fn exact_minimum(self) -> Option<ExactMinimum<'a>> {
        (self.policy_upper_bound() == usize::from(self.bound)).then_some(ExactMinimum(self))
    }
    pub fn offset(&self) -> u8 {
        self.width
    }
    pub fn reported(&self) -> u8 {
        self.events
    }
}

fn run(t: &Table<'_>, mut state: u8, data: &[u8]) -> Result<(u8, u8), Error> {
    // Only called with a checked length at most LIMIT.
    let mut n = 0;
    for &x in data {
        let edge = t.step(state, x).ok_or(Error::Inconsistent)?;
        state = edge.next;
        n += u8::from(edge.event);
    }
    Ok((state, n))
}

/// Verify paired histories and a common list of distinguishing continuations.
/// The receiver supplies its own minimum. A smaller true claim is insufficient.
pub fn check<'a>(
    bytes: &'a [u8],
    evidence: &'a [u8],
    minimum: u8,
) -> Result<LowerBound<'a>, Error> {
    if !(1..=LIMIT as u8).contains(&minimum) {
        return Err(Error::InvalidMinimum);
    }
    let t = Table::parse(bytes).map_err(|_| Error::Table)?;
    let [b'S', b'L', b'0', b'1', size, depth, cols, rest @ ..] = evidence else {
        return Err(Error::Malformed);
    };
    let (n, d, k) = (usize::from(*size), usize::from(*depth), usize::from(*cols));
    if n == 0 || n > LIMIT || n > t.states() || d > LIMIT || k >= n || evidence.len() > MAX_EVIDENCE
    {
        return Err(Error::Malformed);
    }
    let (histories, mut suffixes) = rest.split_at_checked(n * d).ok_or(Error::Malformed)?;
    let mut words = [&[][..]; LIMIT - 1];
    for word in &mut words[..k] {
        let (&width, tail) = suffixes.split_first().ok_or(Error::Malformed)?;
        if !(1..=LIMIT as u8).contains(&width) {
            return Err(Error::Malformed);
        }
        (*word, suffixes) = tail
            .split_at_checked(width as usize)
            .ok_or(Error::Malformed)?;
    }
    if !suffixes.is_empty() {
        return Err(Error::Malformed);
    }
    let mut rows = [[0u8; LIMIT - 1]; LIMIT];
    let mut events = 0;
    for i in 0..n {
        let (s, count) = run(&t, 0, &histories[i * d..(i + 1) * d])?;
        if i == 0 {
            events = count
        } else if count != events {
            return Err(Error::UnequalCount { index: i as u8 });
        }
        for (j, word) in words[..k].iter().enumerate() {
            rows[i][j] = run(&t, s, word)?.1;
        }
        if let Some(j) = rows[..i].iter().position(|r| r == &rows[i]) {
            return Err(Error::Collision {
                first: j as u8,
                second: i as u8,
            });
        }
    }
    if *size < minimum {
        return Err(Error::Insufficient {
            proved: *size,
            required: minimum,
        });
    }
    Ok(LowerBound {
        table: bytes,
        certificate: evidence,
        bound: *size,
        width: *depth,
        events,
    })
}
