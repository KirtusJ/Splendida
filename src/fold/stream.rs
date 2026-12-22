//! Switching checked implementations between chunks. No executable loader.
//!
//! [Stream] compares the returned count and carry with an independent replay
//! of the selected table. [Reports] retains only structurally checked reports.
//! A report is unsuitable as a replay result, even at the same byte offset.
//!
//! ```compile_fail,E0308
//! use splendida::fold::stream::{Stream, Reports};
//! fn release(_: &Stream<'_>) {}
//! fn publish(reports: &Reports<'_>) { release(reports); }
//! ```
//!
//! A bulk count does not carry enough information to continue a scan.
//!
//! ```compile_fail,E0308
//! use splendida::fold::{Checked, stream::Stream};
//! fn resume(total: u64, next: &Checked<'_>) {
//!     let mut stream = Stream::new(total).unwrap();
//!     stream.check(next, 0, b"", |_| Some(0)).unwrap();
//! }
//! ```

//!
//! Even a checked count-only relation cannot replace a complete state map.
//!
//! ```compile_fail,E0308
//! use splendida::fold::{observe::Observed, stream::Stream};
//! fn switch(cursor: &mut Stream<'_>, equality: &Observed<'_>) {
//!     cursor.check(equality, 0, b"", |_| Some(0)).unwrap();
//! }
//! ```

mod history;
mod indexed;
mod resident;
mod transfer;
use super::{Abi, Checked, Profile, Retained, Table};
#[cfg(feature = "shared")]
pub use history::Journal;
pub use history::{ChangeError, History};
pub use indexed::{IndexError, Indexed};
pub use resident::Resident;
#[cfg(feature = "shared")]
pub use resident::SharedData;
pub use transfer::{Landing, Transfer, Waiting};

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Failure {
    DifferentTable,
    Position,
    Length,
    Unavailable,
    ReservedBits,
    UnknownState,
    ImpossibleCount,
    Disagreement,
    InvalidModel,
}

/// A request to an application-owned binding. The seed uses this image's
/// representation and input length fits u32. No loading authority travels
/// with this request. A binding can pin its own separately approved
/// implementation, require exact image identity and decline with None.
#[derive(Debug)]
#[non_exhaustive]
pub struct Request<'a> {
    pub profile: Profile,
    pub abi: Abi,
    pub image: &'a [u8],
    pub seed: u8,
    pub input: &'a [u8],
}

#[derive(Debug, Default, Copy, Clone, PartialEq, Eq)]
struct Progress {
    offset: u64,
    events: u64,
    state: u8,
}

/// A log of *reported* results. Suitable only when the application trusts
/// its own implementation and binding. There is no upgrade to [Stream].
pub struct Reports<'a> {
    policy: &'a [u8],
    accepted: Progress,
}

/// A replay-checked prefix, initially empty, with no public state import.
/// This validates results against the supplied bytes, not their provenance.
pub struct Stream<'a> {
    reports: Reports<'a>,
    model: Table<'a>,
}

impl<'a> Reports<'a> {
    pub fn new(initial: &Checked<'a>) -> Self {
        Self::empty(initial.table())
    }
    /// Only the receiver's policy must outlive the cursor. The checked
    /// program used to open it may retire before the first call.
    pub fn from_retained(initial: &Retained<'a>) -> Self {
        Self::empty(initial.table())
    }
    fn empty(policy: &'a [u8]) -> Self {
        Self {
            policy,
            accepted: Progress::default(),
        }
    }

    pub fn table(&self) -> &'a [u8] {
        self.policy
    }
    pub fn offset(&self) -> u64 {
        self.accepted.offset
    }
    pub fn events(&self) -> u64 {
        self.accepted.events
    }
    /// Abstract state. Never use this as a raw seed.
    pub fn state(&self) -> u8 {
        self.accepted.state
    }

    // Stage every change locally. A dropped callback, invalid result or a
    // disagreement on replay must leave the previous progress reusable.
    fn stage(
        &self,
        code: &Checked<'_>,
        at: u64,
        input: &[u8],
        report: impl FnOnce(Request<'_>) -> Option<u64>,
    ) -> Result<Progress, Failure> {
        if !core::ptr::eq(self.policy, code.table()) && self.policy != code.table() {
            return Err(Failure::DifferentTable);
        }
        if self.offset() != at {
            return Err(Failure::Position);
        }
        let len = u32::try_from(input.len()).map_err(|_| Failure::Length)?;
        let end = at.checked_add(u64::from(len)).ok_or(Failure::Length)?;
        let seed = code.encode(self.state()).ok_or(Failure::InvalidModel)?;
        let word = report(Request {
            profile: code.profile(),
            abi: code.abi(),
            image: code.image(),
            seed,
            input,
        })
        .ok_or(Failure::Unavailable)?;
        if word >> 40 != 0 {
            return Err(Failure::ReservedBits);
        }
        let state = code
            .decode((word >> 32) as u8)
            .ok_or(Failure::UnknownState)?;
        let delta = word as u32;
        if delta > len {
            return Err(Failure::ImpossibleCount);
        }
        if len == 0 && state != self.state() {
            return Err(Failure::Disagreement);
        }
        let events = self
            .events()
            .checked_add(u64::from(delta))
            .ok_or(Failure::Length)?;
        Ok(Progress {
            offset: end,
            state,
            events,
        })
    }

    /// Accept a well-shaped word. A false in-range answer can pass.
    /// No callback on a mismatched table, offset, or excessive length.
    pub fn record(
        &mut self,
        code: &Checked<'_>,
        at: u64,
        input: &[u8],
        report: impl FnOnce(Request<'_>) -> Option<u64>,
    ) -> Result<(), Failure> {
        self.accepted = self.stage(code, at, input, report)?;
        Ok(())
    }
}

impl<'a> Stream<'a> {
    /// No borrow of a code allocation survives retirement. Every subsequent
    /// call must still present a checked implementation of this exact table.
    pub fn from_retained(initial: &Retained<'a>) -> Result<Self, Failure> {
        Ok(Self {
            reports: Reports::from_retained(initial),
            model: Table::parse(initial.table()).map_err(|_| Failure::InvalidModel)?,
        })
    }

    /// Start at abstract state zero. The only retained borrow is the
    /// receiver's exact canonical table. The implementation may vary.
    pub fn new(initial: &Checked<'a>) -> Result<Self, Failure> {
        Ok(Self {
            reports: Reports::new(initial),
            model: Table::parse(initial.table()).map_err(|_| Failure::InvalidModel)?,
        })
    }

    pub fn table(&self) -> &'a [u8] {
        self.reports.table()
    }
    pub fn offset(&self) -> u64 {
        self.reports.offset()
    }
    pub fn events(&self) -> u64 {
        self.reports.events()
    }
    /// Abstract state. The active request supplies its own encoded seed.
    pub fn state(&self) -> u8 {
        self.reports.state()
    }

    /// Replay the chunk before committing the new offset, state and total.
    /// A failed check preserves progress. Effects outside the checker, such
    /// as file reads or UI updates, remain the caller's responsibility.
    pub fn check(
        &mut self,
        code: &Checked<'_>,
        at: u64,
        input: &[u8],
        report: impl FnOnce(Request<'_>) -> Option<u64>,
    ) -> Result<(), Failure> {
        let next = self.reports.stage(code, at, input, report)?;
        let mut state = self.state();
        let mut total = self.events();
        for &b in input {
            let t = self.model.step(state, b).ok_or(Failure::InvalidModel)?;
            state = t.next;
            // One bit per byte, so the validated end bounds this sum.
            total = total
                .checked_add(u64::from(t.event))
                .ok_or(Failure::Length)?;
        }
        if (total, state) != (next.events, next.state) {
            return Err(Failure::Disagreement);
        }
        self.reports.accepted = next;
        Ok(())
    }
}

/// Independently replay one isolated call from any represented logical
/// state. This validates the returned count and successor only. It does
/// not grant a prefix, create a resumable cursor or import prior totals.
pub fn replay_call(
    code: &Checked<'_>,
    state: u8,
    input: &[u8],
    report: impl FnOnce(Request<'_>) -> Option<u64>,
) -> Result<(u64, u8), Failure> {
    let mut once = Stream::new(code)?;
    // stage() encodes the logical state before invoking the callback.
    once.reports.accepted.state = state;
    once.check(code, 0, input, report)?;
    Ok((once.events(), once.state()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fold::check;

    // Reach the last position algebraically instead of allocating a huge file.
    #[test]
    fn last_byte_then_no_rollover() {
        let code = check(
            Abi::Windows,
            include_bytes!("../../examples/fold/pair-windows.bin"),
            include_bytes!("../../examples/fold/crlf.ft01"),
            include_bytes!("../../examples/fold/pair-windows.sf01"),
        )
        .unwrap();
        let mut s = Stream::new(&code).unwrap();
        s.reports.accepted = Progress {
            offset: u64::MAX - 1,
            events: 0,
            state: 1,
        };
        s.check(&code, u64::MAX - 1, b"\n", |_| Some(1)).unwrap();
        s.check(&code, u64::MAX, b"", |_| Some(0)).unwrap();
        assert_eq!(
            s.check(&code, u64::MAX, b"\r", |_| panic!()),
            Err(Failure::Length)
        );
        assert_eq!((s.offset(), s.events(), s.state()), (u64::MAX, 1, 0));
    }
}
