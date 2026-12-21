//! Scoped replay for small tables. The cache never leaves the stream.
//!
//! A table borrow alone cannot construct the replay capability.
//!
//! ```compile_fail,E0599
//! use splendida::fold::stream::{Reports, Indexed};
//! fn attach<'a, 'p>(r: &'a mut Reports<'p>) -> Indexed<'a, 'p> {
//!     r.indexed().unwrap()
//! }
//! ```
//!
//! While a cache is active its owner cannot replace the underlying stream.
//!
//! ```compile_fail,E0499
//! use splendida::fold::stream::Stream;
//! fn replace<'a>(s: &mut Stream<'a>, x: &mut Stream<'a>) {
//!     let view = s.indexed().unwrap();
//!     core::mem::swap(s, x);
//!     let _ = view.state();
//! }
//! ```
use super::{Checked, Failure, Request, Stream, Table};
#[cfg(test)]
#[path = "index_tests.rs"]
mod tests;

/// Limits on a replay optimization. An unsupported table can still use
/// ordinary stream replay. A mismatch warrants investigation.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum IndexError {
    TooManyStates,
    TooManyClasses,
    Inconsistent,
}

/// One exclusive borrow, one fixed table, no exposed cache or import path.
pub struct Indexed<'s, 'a> {
    owner: &'s mut Stream<'a>,
    map: Map,
}

struct Map {
    class: [u8; 256],
    cells: [u8; 256],
}

impl Map {
    fn derive(table: &Table<'_>) -> Result<Self, IndexError> {
        if table.states() > 16 {
            return Err(IndexError::TooManyStates);
        }
        let mut class = [0u8; 256];
        // Refine the current partition by one full row. Distinct columns
        // of any prefix can never merge as further rows are considered.
        for q in 0..table.states() {
            let row = table.row(q as u8).ok_or(IndexError::Inconsistent)?;
            let old = class;
            let mut reps = [0usize; 16];
            let mut used = 0;
            for b in 0..256 {
                let j = reps[..used]
                    .iter()
                    .position(|&x| old[b] == old[x] && row[b] == row[x]);
                class[b] = match j {
                    Some(k) => k as u8,
                    None if used == 16 => return Err(IndexError::TooManyClasses),
                    None => {
                        reps[used] = b;
                        used += 1;
                        (used - 1) as u8
                    }
                };
            }
        }
        let mut cells = [0u8; 256];
        for q in 0..table.states() {
            let row = table.row(q as u8).ok_or(IndexError::Inconsistent)?;
            for (t, c) in row.iter().zip(class) {
                cells[16 * q + usize::from(c)] = t.next * 16 + u8::from(t.event);
            }
        }
        let candidate = Self { class, cells };
        candidate.validate(table)?;
        Ok(candidate)
    }

    // One executable step function for construction checks and live use.
    // Phase is the previous packed result. The event does not feed back.
    #[inline(always)]
    fn step(&self, phase: u8, b: u8) -> u8 {
        let key = (phase & 0xf0) | self.class[usize::from(b)];
        self.cells[usize::from(key)]
    }

    fn validate(&self, t: &Table<'_>) -> Result<(), IndexError> {
        if t.states() > 16 || self.class.iter().any(|&x| x >= 16) {
            return Err(IndexError::Inconsistent);
        }
        for s in 0..t.states() as u8 {
            for b in 0..=255 {
                let rule = t.step(s, b).ok_or(IndexError::Inconsistent)?;
                let cell = self.step(s << 4, b);
                if cell >> 4 != rule.next || cell & 15 != u8::from(rule.event) {
                    return Err(IndexError::Inconsistent);
                }
            }
        }
        Ok(())
    }
}

impl<'a> Stream<'a> {
    /// Prepare once per active stream. Checks all states including those
    /// never reached on the current prefix. Drop the view for normal replay.
    pub fn indexed(&mut self) -> Result<Indexed<'_, 'a>, IndexError> {
        let map = Map::derive(&self.model)?;
        Ok(Indexed { owner: self, map })
    }
}

impl Indexed<'_, '_> {
    pub fn offset(&self) -> u64 {
        self.owner.offset()
    }
    pub fn events(&self) -> u64 {
        self.owner.events()
    }
    pub fn state(&self) -> u8 {
        self.owner.state()
    }

    /// Same checked callback and commit boundary as [Stream::check].
    /// A failed operation leaves the last accepted prefix unchanged.
    pub fn check(
        &mut self,
        code: &Checked<'_>,
        at: u64,
        input: &[u8],
        report: impl FnOnce(Request<'_>) -> Option<u64>,
    ) -> Result<(), Failure> {
        if usize::from(self.state()) >= self.owner.model.states() {
            return Err(Failure::InvalidModel);
        }
        let next = self.owner.reports.stage(code, at, input, report)?;
        let mut phase = self.state() << 4;
        let mut total = self.events();
        // stage checked that offset + length fits u64. At most one event
        // per byte, including the earlier accepted prefix.
        for &b in input {
            phase = self.map.step(phase, b);
            total += u64::from(phase & 1);
        }
        if (total, phase >> 4) != (next.events, next.state) {
            return Err(Failure::Disagreement);
        }
        self.owner.reports.accepted = next;
        Ok(())
    }
}
