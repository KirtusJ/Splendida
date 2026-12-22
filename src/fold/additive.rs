//! Decide whether an FT01 policy computes an exact radix sum.
//! A rejected policy may be perfectly valid. This is an extra property.
use super::{Table, Transition};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A row was unavailable in a parsed table.
    MissingRow(u8),
    /// First failed equation, ordered by state and input byte.
    Mismatch {
        state: u8,
        byte: u8,
        required: u16,
        actual: u16,
    },
}

/// Logical FT01 states are numbered 0..radix. Weights can equal the
/// radix, including 256. Keep the receiver's policy attached.
#[derive(Debug)]
pub struct Evidence<'t, 'a> {
    policy: &'t Table<'a>,
    weights: [u16; 256],
}

fn value(radix: u16, cell: Transition) -> u16 {
    u16::from(cell.next) + if cell.event { radix } else { 0 }
}

pub fn check<'t, 'a>(policy: &'t Table<'a>) -> Result<Evidence<'t, 'a>, Error> {
    let radix = policy.states() as u16;
    let weights = policy
        .row(0)
        .ok_or(Error::MissingRow(0))?
        .map(|x| value(radix, x));
    for i in 1..radix {
        let state = i as u8;
        let row = policy.row(state).ok_or(Error::MissingRow(state))?;
        for (byte, cell) in row.into_iter().enumerate() {
            let required = i + weights[byte];
            let actual = value(radix, cell);
            if actual != required {
                return Err(Error::Mismatch {
                    state,
                    byte: byte as u8,
                    required,
                    actual,
                });
            }
        }
    }
    Ok(Evidence { policy, weights })
}

impl<'t, 'a> Evidence<'t, 'a> {
    pub fn policy(&self) -> &'t Table<'a> {
        self.policy
    }
    pub fn weights(&self) -> &[u16; 256] {
        &self.weights
    }
}
