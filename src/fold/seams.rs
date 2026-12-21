//! Reconstruct the exact logical state at an arbitrary chunk boundary.
//! This is a property of an FT01 table and a specified start state.
//! Matching an instruction image to the same table is a separate obligation.
use super::Table;

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Error {
    Table,
    State,
    /// Prefixes [last] and [first, last] disagree. The same final byte
    /// would have to seed two different states.
    Conflict {
        first: u8,
        last: u8,
        short: u8,
        long: u8,
    },
}

/// Owned seed vector borrowing precisely the policy used to compute it.
#[derive(Debug)]
pub struct Cuts<'a> {
    policy: &'a [u8],
    start: u8,
    next: [u8; 256],
}

impl<'a> Cuts<'a> {
    pub fn derive(policy: &'a [u8], start: u8) -> Result<Self, Error> {
        let table = Table::parse(policy).map_err(|_| Error::Table)?;
        let next = table.row(start).ok_or(Error::State)?.map(|step| step.next);
        // The start row and each successor row are read at most once.
        // Unreachable rows need not agree. Event bits may depend on state.
        let mut done = [false; 256];
        done[usize::from(start)] = true;
        for (i, &s) in next.iter().enumerate() {
            if done[usize::from(s)] {
                continue;
            }
            let row = table.row(s).ok_or(Error::Table)?;
            for (j, (&short, long)) in next.iter().zip(row).enumerate() {
                if short != long.next {
                    return Err(Error::Conflict {
                        first: i as u8,
                        last: j as u8,
                        short,
                        long: long.next,
                    });
                }
            }
            done[usize::from(s)] = true;
        }
        Ok(Self {
            policy,
            start,
            next,
        })
    }
    pub fn policy(&self) -> &'a [u8] {
        self.policy
    }
    /// State after the supplied immutable prefix. Empty means the registered
    /// initial state. Callers choose a cut in their own input (a slice).
    pub fn after(&self, prefix: &[u8]) -> u8 {
        prefix
            .last()
            .map_or(self.start, |b| self.next[usize::from(*b)])
    }
}
