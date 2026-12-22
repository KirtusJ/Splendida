//! Transfer a replayed prefix to a different implementation of the same
//! policy pair. Passing a word from an untrusted callback as a seed would
//! lose the independent replay guarantee, so only Stream can start this path.
//!
//! ```compile_fail,E0599
//! use splendida::{cascade::{Bound,Quotient},fold::stream::Reports};
//! fn attempt(s: &Reports<'_>, f: &Quotient<'_>, g: &Bound<'_>) {
//!     let _ = s.transfer(f, g);
//! }
//! ```
//!
//! ```compile_fail,E0599
//! use splendida::fold::stream::Waiting;
//! fn attempt(s: Waiting<'_>) { let _ = s.open(); }
//! ```
use super::{Failure, Progress, Reports, Stream, Table};
use crate::{
    cascade::{Bound, Quotient},
    handoff::{self, Handoff, Pending},
};

/// Replay-backed outcome. No raw state, even a valid one, can construct it.
#[derive(Debug)]
#[must_use]
pub enum Transfer<'t> {
    Ready(Landing<'t>),
    Pending(Waiting<'t>),
}

#[derive(Debug)]
pub struct Landing<'t> {
    policy: &'t [u8],
    progress: Progress,
}
impl<'t> Landing<'t> {
    pub fn open(self) -> Result<Stream<'t>, Failure> {
        Ok(Stream {
            reports: Reports {
                policy: self.policy,
                accepted: self.progress,
            },
            model: Table::parse(self.policy).map_err(|_| Failure::InvalidModel)?,
        })
    }
}

#[derive(Debug)]
pub struct Waiting<'t> {
    to: &'t Bound<'t>,
    choices: Pending<'t>,
    offset: u64,
    events: u64,
}

fn retain<'t>(
    to: &'t Bound<'t>,
    result: Handoff<'t>,
    offset: u64,
    events: u64,
) -> Result<Transfer<'t>, Failure> {
    match result {
        Handoff::Ready(r) => {
            r.encode(to).map_err(|_| Failure::InvalidModel)?;
            Ok(Transfer::Ready(Landing {
                policy: to.native().table(),
                progress: Progress {
                    offset,
                    events,
                    state: r.class(),
                },
            }))
        }
        Handoff::Pending(choices) => Ok(Transfer::Pending(Waiting {
            to,
            choices,
            offset,
            events,
        })),
    }
}

impl Stream<'_> {
    /// A replayed prefix starts from state zero. Both maps must preserve
    /// reset. The checked source table pins the meaning of this progress.
    pub fn transfer<'t>(
        &self,
        src: &Quotient<'_>,
        to: &'t Bound<'t>,
    ) -> Result<Transfer<'t>, Failure> {
        if self.table() != src.target() {
            return Err(Failure::DifferentTable);
        }
        let alt = handoff::begin(src, self.state(), to.quotient()).map_err(|e| match e {
            handoff::Error::DifferentCircuit => Failure::DifferentTable,
            _ => Failure::InvalidModel,
        })?;
        retain(to, alt, self.offset(), self.events())
    }
}

impl<'t> Waiting<'t> {
    pub fn offset(&self) -> u64 {
        self.offset
    }
    pub fn events(&self) -> u64 {
        self.events
    }
    pub fn possible(&self) -> impl Iterator<Item = u8> + '_ {
        self.choices.possible()
    }
    /// Advance only through the earliest exact destination. The tail remains
    /// for the next checked call. The prior snapshot can always be retried.
    pub fn advance<'i>(
        &self,
        at: u64,
        input: &'i [u8],
    ) -> Result<(Transfer<'t>, &'i [u8]), Failure> {
        if self.offset != at {
            return Err(Failure::Position);
        }
        // An early resolution may leave a long, untouched tail. Inspect
        // at most one byte past the last representable offset, then
        // reconstruct the tail from the original input.
        let cap = usize::try_from(u64::MAX - at)
            .unwrap_or(usize::MAX)
            .saturating_add(1);
        let p = self
            .choices
            .advance(&input[..input.len().min(cap)])
            .map_err(|_| Failure::InvalidModel)?;
        let add = |prior: u64, n: usize| {
            prior
                .checked_add(u64::try_from(n).map_err(|_| Failure::Length)?)
                .ok_or(Failure::Length)
        };
        Ok((
            retain(
                self.to,
                p.outcome,
                add(at, p.consumed)?,
                add(self.events, p.events)?,
            )?,
            &input[p.consumed..],
        ))
    }
}
