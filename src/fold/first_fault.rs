//! First entry to an absorbing state. Policies may count other things;
//! this optional rule accepts only a single, non-repeating fault event.
use super::{Checked, Table, Transition};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Table,
    State,
    Mismatch {
        state: u8,
        byte: u8,
        edge: Transition,
    },
    Policy,
}

/// Certificate tied to the caller's immutable, canonical FT01 bytes.
#[derive(Debug)]
pub struct FirstFault<'a> {
    policy: &'a [u8],
    table: Table<'a>,
    fault: u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// The seed was already the absorbing state. No event occurs.
    Already,
    /// First event, with its zero-based byte offset in this slice.
    Entered(usize),
    /// No event. Return the final abstract state, not its machine encoding.
    Clear(u8),
}

impl<'a> FirstFault<'a> {
    /// Require mark(q) + event = mark(next) on *every* edge, where
    /// mark(q) is one exactly at the chosen fault state. No heap use.
    pub fn check(policy: &'a [u8], fault: u8) -> Result<Self, Error> {
        let table = Table::parse(policy).map_err(|_| Error::Table)?;
        if usize::from(fault) >= table.states() {
            return Err(Error::State);
        }
        for q in 0..table.states() {
            let state = q as u8;
            let row = table.row(state).ok_or(Error::State)?;
            for (b, edge) in row.into_iter().enumerate() {
                if u8::from(state == fault) + u8::from(edge.event) != u8::from(edge.next == fault) {
                    return Err(Error::Mismatch {
                        state,
                        byte: b as u8,
                        edge,
                    });
                }
            }
        }
        Ok(Self {
            policy,
            table,
            fault,
        })
    }

    /// Exact state representative for an independently checked implementation.
    /// No permission to execute the bytes is implied.
    pub fn representative(&self, program: &Checked<'_>) -> Result<u8, Error> {
        if self.policy != program.table() {
            return Err(Error::Policy);
        }
        program.encode(self.fault).ok_or(Error::State)
    }

    /// Stop at the first event. This timing depends on the data.
    pub fn scan(&self, seed: u8, input: &[u8]) -> Result<Outcome, Error> {
        if usize::from(seed) >= self.table.states() {
            return Err(Error::State);
        }
        if seed == self.fault {
            return Ok(Outcome::Already);
        }
        let mut state = seed;
        for (i, &byte) in input.iter().enumerate() {
            state = self.table.step(state, byte).ok_or(Error::State)?.next;
            if state == self.fault {
                return Ok(Outcome::Entered(i));
            }
        }
        Ok(Outcome::Clear(state))
    }
}
