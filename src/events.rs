//! Check cumulative event locations independently of any packed layout.
//! Each submitted report is interpreted at the end of one observed chunk.
//! An absence concerns this prefix only. The caller decides where EOF is.

use crate::fold::Table;

/// An observation, including a zero-based *stream* offset if found.
/// A copy of this value cannot be installed as prior evidence.
#[derive(Debug, Default, Copy, Clone, Eq, PartialEq)]
pub struct Observation {
    pub length: u64,
    pub count: u64,
    pub state: u8,
    pub offset: Option<u64>,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum Error {
    Overflow,
    Policy,
    Mismatch { expected: Observation },
}

/// Sequential replay from the receiver's policy and initial state zero.
/// No index, heap allocation, lookup image or submitted code is needed.
///
/// A failed chunk does not change the accepted prefix. If the caller
/// continues it must replay the same input or deliberately start a new
/// branch. This object does not record the bytes or attest their source.
///
/// ```compile_fail,E0616
/// use splendida::events::{Audit, Observation};
/// fn restore(a: &mut Audit<'_, '_>, report: Observation) {
///     a.accepted = report;
/// }
/// ```
#[derive(Debug)]
pub struct Audit<'a, 'p> {
    policy: &'a Table<'p>,
    ordinal: u64,
    accepted: Observation,
}

impl<'a, 'p> Audit<'a, 'p> {
    pub fn start(policy: &'a Table<'p>, ordinal: u64) -> Self {
        Self {
            policy,
            ordinal,
            accepted: Observation::default(),
        }
    }

    pub fn ordinal(&self) -> u64 {
        self.ordinal
    }

    pub fn accepted(&self) -> Observation {
        self.accepted
    }

    /// Compare all four fields. For each event compare its zero-based
    /// ordinal before incrementing the count. Length bounds both totals.
    pub fn verify(&mut self, chunk: &[u8], proposed: Observation) -> Result<(), Error> {
        let mut v = self.accepted;
        let n = u64::try_from(chunk.len()).map_err(|_| Error::Overflow)?;
        v.length.checked_add(n).ok_or(Error::Overflow)?;
        for &byte in chunk {
            let tr = self.policy.step(v.state, byte).ok_or(Error::Policy)?;
            v.state = tr.next;
            if tr.event {
                if v.count == self.ordinal {
                    v.offset = Some(v.length);
                }
                v.count += 1;
            }
            v.length += 1;
        }
        if v != proposed {
            return Err(Error::Mismatch { expected: v });
        }
        self.accepted = v;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_event_and_overflow() {
        let p = Table::parse(b"FT01\0\xff\0\x01").unwrap();
        for k in [u64::MAX - 1, u64::MAX] {
            let mut replay = Audit::start(&p, k);
            replay.accepted = Observation {
                length: u64::MAX - 1,
                count: u64::MAX - 1,
                state: 0,
                offset: None,
            };
            let last = Observation {
                length: u64::MAX,
                count: u64::MAX,
                state: 0,
                offset: (k < u64::MAX).then_some(k),
            };
            assert_eq!(replay.verify(&[0], last), Ok(()));
            assert_eq!(replay.verify(&[0], last), Err(Error::Overflow));
            assert_eq!(replay.verify(&[], last), Ok(()));
            assert_eq!(replay.accepted(), last);
        }
    }
}
