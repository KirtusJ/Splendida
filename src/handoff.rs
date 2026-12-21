//! Exact transfer between two validated quotients of the same cascade.
//!
//! A compact machine may lose distinctions needed by its replacement.
//! Pending progress exposes only a set of alternatives. In particular,
//! it does not admit a conversion to a Ready continuation.
//!
//! ```compile_fail,E0308
//! use splendida::handoff::{Pending, Ready};
//! fn continue_from(_: Ready<'_>) {}
//! fn attempt(p: Pending<'_>) { continue_from(p); }
//! ```
//! ```compile_fail,E0599
//! use splendida::{handoff::Pending,cascade::Bound};
//! fn attempt(p: Pending<'_>, b: &Bound<'_>) { let _ = p.encode(b); }
//! ```
//!
//! The supplied source state and subsequent input must be authentic.
//! No function here recovers the original history or authorizes execution.

use crate::{
    cascade::{Bound, Quotient},
    fold::Table,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    DifferentCircuit,
    UnknownSource,
    DifferentDestination,
    Inconsistent,
}

fn same(a: &Quotient<'_>, b: &Quotient<'_>) -> bool {
    let x = a.inputs();
    let y = b.inputs();
    x.left == y.left && x.clear == y.clear && x.raised == y.raised
}

#[derive(Default, Debug)]
struct Set([u64; 4]);
impl Set {
    fn add(&mut self, c: u8) {
        self.0[usize::from(c / 64)] |= 1u64 << (c % 64);
    }
    fn members(&self) -> impl Iterator<Item = u8> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &word)| {
            let mut bits = word;
            core::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let bit = bits.trailing_zeros() as u8;
                bits &= bits - 1;
                Some((i as u8) * 64 + bit)
            })
        })
    }
}

/// Exactly one current destination class, relative to all permitted starts.
#[derive(Debug)]
pub struct Ready<'t> {
    destination: &'t Quotient<'t>,
    class: u8,
}
impl Ready<'_> {
    pub fn class(&self) -> u8 {
        self.class
    }
    /// Use only an encoding of this very quotient. Comparing just the
    /// resulting transition table need not identify the class map.
    pub fn encode(&self, binding: &Bound<'_>) -> Result<u8, Error> {
        let other = binding.quotient();
        let q = self.destination;
        if !same(q, other) || q.target() != other.target() || q.proof() != other.proof() {
            return Err(Error::DifferentDestination);
        }
        binding
            .native()
            .encode(self.class)
            .ok_or(Error::Inconsistent)
    }
}

#[derive(Debug)]
pub struct Pending<'t> {
    destination: &'t Quotient<'t>,
    candidates: Set,
}

#[derive(Debug)]
#[must_use]
pub enum Handoff<'t> {
    Ready(Ready<'t>),
    Pending(Pending<'t>),
}

/// Consume the prefix ending at the first exact destination, if any.
/// The caller retains the count accumulated before this chunk.
#[derive(Debug)]
#[must_use]
pub struct Progress<'t, 'input> {
    pub outcome: Handoff<'t>,
    pub events: usize,
    pub consumed: usize,
    pub rest: &'input [u8],
}

fn assess<'t>(to: &'t Quotient<'t>, set: Set) -> Result<Handoff<'t>, Error> {
    let unique = {
        let mut choices = set.members();
        let first = choices.next().ok_or(Error::Inconsistent)?;
        choices.next().is_none().then_some(first)
    };
    Ok(match unique {
        Some(class) => Handoff::Ready(Ready {
            destination: to,
            class,
        }),
        None => Handoff::Pending(Pending {
            destination: to,
            candidates: set,
        }),
    })
}

/// Resolve a source state from the *whole* fiber, including unreachable pairs.
pub fn begin<'t>(
    src: &Quotient<'_>,
    class: u8,
    to: &'t Quotient<'t>,
) -> Result<Handoff<'t>, Error> {
    if !same(src, to) {
        return Err(Error::DifferentCircuit);
    }
    let mut candidates = Set::default();
    for (a, b) in src.pairs(class) {
        candidates.add(to.class(a, b).ok_or(Error::Inconsistent)?);
    }
    if candidates.members().next().is_none() {
        return Err(Error::UnknownSource);
    }
    assess(to, candidates)
}

/// Decode with the source's representation before considering a transfer.
pub fn from_native<'t>(
    src: &Bound<'_>,
    seed: u8,
    to: &'t Quotient<'t>,
) -> Result<Handoff<'t>, Error> {
    begin(
        src.quotient(),
        src.native().decode(seed).ok_or(Error::UnknownSource)?,
        to,
    )
}

impl<'t> Pending<'t> {
    /// Diagnostic alternatives, in ascending order. No arbitrary representative.
    pub fn possible(&self) -> impl Iterator<Item = u8> + '_ {
        self.candidates.members()
    }

    /// A zero-length input preserves ambiguity. No time to convergence is assumed.
    /// At most 256 table steps per byte and no dynamic allocation.
    pub fn advance<'i>(&self, bytes: &'i [u8]) -> Result<Progress<'t, 'i>, Error> {
        let to = self.destination;
        let table = Table::parse(to.target()).map_err(|_| Error::Inconsistent)?;
        let mut events = 0usize;
        let mut current = Pending {
            destination: to,
            candidates: Set(self.candidates.0),
        };
        for (i, &byte) in bytes.iter().enumerate() {
            let mut next = Set::default();
            let mut bit = None;
            for state in current.possible() {
                let tr = table.step(state, byte).ok_or(Error::Inconsistent)?;
                if bit.is_some_and(|e| e != tr.event) {
                    return Err(Error::Inconsistent);
                }
                bit = Some(tr.event);
                next.add(tr.next);
            }
            events += usize::from(bit.ok_or(Error::Inconsistent)?);
            match assess(to, next)? {
                Handoff::Pending(p) => current = p,
                ready @ Handoff::Ready(_) => {
                    return Ok(Progress {
                        outcome: ready,
                        events,
                        consumed: i + 1,
                        rest: &bytes[i + 1..],
                    })
                }
            }
        }
        Ok(Progress {
            outcome: Handoff::Pending(current),
            events,
            consumed: bytes.len(),
            rest: &bytes[bytes.len()..],
        })
    }
}
