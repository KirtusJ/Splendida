//! Change policy after a replayed prefix without retaining its input bytes.
//! The observed graph stores membership only. It can reveal which bytes
//! were present in a state, and has no authority over input provenance.
use super::{Checked, Failure, Progress, Reports, Request, Resident, Retained, Stream, Table};
#[cfg(feature = "shared")]
mod journal;
#[cfg(feature = "shared")]
pub use journal::Journal;

/// A conflict on the observed graph, in logical state numbers. The first
/// conflict in graph traversal order need not be the earliest one in time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChangeError {
    /// The old source state and input force different event bits.
    Event {
        state: u8,
        byte: u8,
        before: bool,
        after: bool,
    },
    /// One old state would need two target states. Even a prefix with
    /// exactly the same event trace can fail this conservative test.
    Split {
        state: u8,
        first: u8,
        second: u8,
    },
    InvalidModel,
}

/// A replayed prefix and one bit per observed (logical state, byte) pair.
/// Progress comes only from replay starting at reset and checked policy
/// changes. There is no import of reports, past totals or raw seeds.
pub struct History<'p> {
    stream: Stream<'p>,
    seen: [[u64; 4]; 256],
}

impl core::fmt::Debug for History<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("History")
            .field("offset", &self.offset())
            .field("events", &self.events())
            .field("state", &self.state())
            .finish_non_exhaustive()
    }
}

impl<'p> History<'p> {
    fn empty(table: &'p [u8]) -> Result<Self, Failure> {
        Ok(Self {
            stream: Stream {
                reports: Reports::empty(table),
                model: Table::parse(table).map_err(|_| Failure::InvalidModel)?,
            },
            seen: [[0; 4]; 256],
        })
    }

    /// Start empty. The original program may retire after this call.
    pub fn from_retained(initial: &Retained<'p>) -> Result<Self, Failure> {
        Self::empty(initial.table())
    }

    pub fn new(initial: &Checked<'p>) -> Result<Self, Failure> {
        Self::empty(initial.table())
    }

    /// Start at reset with checked dense data. This grants no program claim.
    pub fn from_resident(initial: &Resident<'p>) -> Result<Self, Failure> {
        Self::empty(initial.table())
    }

    pub fn table(&self) -> &'p [u8] {
        self.stream.table()
    }
    pub fn offset(&self) -> u64 {
        self.stream.offset()
    }
    pub fn events(&self) -> u64 {
        self.stream.events()
    }
    pub fn state(&self) -> u8 {
        self.stream.state()
    }

    /// Same request and replay boundary as [Stream::check]. A failure
    /// changes neither the accepted progress nor the set of observations.
    pub fn check(
        &mut self,
        code: &Checked<'_>,
        at: u64,
        input: &[u8],
        report: impl FnOnce(Request<'_>) -> Option<u64>,
    ) -> Result<(), Failure> {
        let next = self.stream.reports.stage(code, at, input, report)?;
        self.replay(input, next)
    }

    /// Compute a result from the dense reader, then independently replay
    /// FT01 before accepting either progress or observations.
    pub fn check_resident(
        &mut self,
        reader: &Resident<'_>,
        at: u64,
        input: &[u8],
    ) -> Result<(), Failure> {
        let next = reader.stage(self, at, input)?;
        self.replay(input, next)
    }

    fn replay(&mut self, input: &[u8], next: Progress) -> Result<(), Failure> {
        let mut seen = self.seen;
        let mut state = self.state();
        let mut events = self.events();
        for &byte in input {
            let edge = self
                .stream
                .model
                .step(state, byte)
                .ok_or(Failure::InvalidModel)?;
            seen[usize::from(state)][usize::from(byte) / 64] |= 1u64 << (byte % 64);
            state = edge.next;
            events = events
                .checked_add(u64::from(edge.event))
                .ok_or(Failure::Length)?;
        }
        if (events, state) != (next.events, next.state) {
            return Err(Failure::Disagreement);
        }
        self.seen = seen;
        self.stream.reports.accepted = next;
        Ok(())
    }

    /// Preserve every event of the accepted prefix under the target policy.
    /// Reset maps to reset. Every observed edge forces its successor's map,
    /// so all reachable assignments are unique. Unobserved edges are free
    /// to change. Multiple old states may merge, but none may split.
    ///
    /// The result borrows only the new policy. The source remains usable
    /// on success or refusal, including if the caller abandons a change.
    pub fn retarget<'t>(&self, to: &Retained<'t>) -> Result<History<'t>, ChangeError> {
        self.project(to.table())
    }

    /// Apply the same prefix criterion as [History::retarget] with a
    /// receiver-checked dense table as the destination.
    pub fn retarget_resident<'t>(&self, to: &Resident<'t>) -> Result<History<'t>, ChangeError> {
        self.project(to.table())
    }

    fn project<'t>(&self, table: &'t [u8]) -> Result<History<'t>, ChangeError> {
        use ChangeError::{Event, InvalidModel, Split};
        let mut target = History::empty(table).map_err(|_| InvalidModel)?;
        let mut map = [None; 256];
        map[0] = Some(0);
        let mut queue = [0u8; 256];
        let (mut head, mut tail) = (0, 1);
        while head < tail {
            let state = queue[head];
            head += 1;
            let mapped = map[usize::from(state)].ok_or(InvalidModel)?;
            for (block, mut bits) in self.seen[usize::from(state)].into_iter().enumerate() {
                // Merged states retain the union for subsequent changes.
                target.seen[usize::from(mapped)][block] |= bits;
                while bits != 0 {
                    let byte = (block * 64 + bits.trailing_zeros() as usize) as u8;
                    bits &= bits - 1;
                    let old = self.stream.model.step(state, byte).ok_or(InvalidModel)?;
                    let new = target.stream.model.step(mapped, byte).ok_or(InvalidModel)?;
                    if old.event != new.event {
                        return Err(Event {
                            state,
                            byte,
                            before: old.event,
                            after: new.event,
                        });
                    }
                    let slot = &mut map[usize::from(old.next)];
                    match *slot {
                        Some(first) if first != new.next => {
                            return Err(Split {
                                state: old.next,
                                first,
                                second: new.next,
                            });
                        }
                        Some(_) => {}
                        None => {
                            // Each of the 256 possible states enters once.
                            *slot = Some(new.next);
                            queue[tail] = old.next;
                            tail += 1;
                        }
                    }
                }
            }
        }
        // Unreachable observations cannot arise by checked replay. Treat
        // any such ledger inconsistency as an error, never as permission
        // to forget a row. This cannot detect a missing observation.
        if self
            .seen
            .iter()
            .zip(map.iter())
            .any(|(bits, assigned)| assigned.is_none() && bits.iter().any(|&v| v != 0))
        {
            return Err(InvalidModel);
        }
        // Every recorded edge lies on a path from reset. This includes
        // the final successor even when its own row has no outgoing edge.
        target.stream.reports.accepted = Progress {
            offset: self.offset(),
            events: self.events(),
            state: map[usize::from(self.state())].ok_or(InvalidModel)?,
        };
        Ok(target)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fold::{Abi, Profile};

    #[test]
    fn never_discard_a_disconnected_row() {
        let retained = Retained::check(
            Profile::Ef01,
            Abi::Windows,
            include_bytes!("../../../examples/fold/pair-windows.bin"),
            include_bytes!("../../../examples/fold/crlf.ft01"),
            include_bytes!("../../../examples/fold/pair-windows.sf01"),
        )
        .unwrap();
        let mut h = History::from_retained(&retained).unwrap();
        assert!(h.retarget(&retained).is_ok());
        h.seen[1][0] = 1 << 10;
        assert_eq!(
            h.retarget(&retained).unwrap_err(),
            ChangeError::InvalidModel
        );
    }
}
