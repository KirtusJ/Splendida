//! Transfer an EF01 certificate to the EW01 event-index layout.
//!
//! This recognizer follows the control targets in the supplied image and
//! checks both halves of the original body across the insertion. It does
//! not invoke the Emperor encoder or make executable memory.
//!
//! ```compile_fail,E0308
//! use splendida::fold::{scatter,Checked};
//! fn needs_writes(_:scatter::Checked<'_>){}
//! fn attempt(count:Checked<'_>){needs_writes(count)}
//! ```
use super::{native, Abi, Profile, Table};

pub const MAX_IMAGE: usize = 245;

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Error {
    Source,
    Code,
    Length,
    State,
    Result,
    Slot(usize),
}

struct Read<'a> {
    b: &'a [u8],
    at: usize,
}
impl Read<'_> {
    fn expect(&mut self, bytes: &[u8]) -> Option<()> {
        let after = self.at.checked_add(bytes.len())?;
        if self.b.get(self.at..after)? != bytes {
            return None;
        }
        self.at = after;
        Some(())
    }
    fn branch(&mut self, op: &[u8]) -> Option<usize> {
        self.expect(op)?;
        let k = self.at;
        let d = if op.len() == 1 {
            self.at += 1;
            i32::from(*self.b.get(k)? as i8)
        } else {
            self.at += 4;
            i32::from_le_bytes(self.b.get(k..self.at)?.try_into().ok()?)
        };
        let dest = usize::try_from((self.at as i64) + i64::from(d)).ok()?;
        (dest < self.b.len()).then_some(dest)
    }
}

// Offsets are recovered from the receiver's source and the proposed
// instruction boundaries. No displacement constants are copied from a producer.
fn layout(src: &super::Checked<'_>, image: &[u8]) -> Option<()> {
    if image.len() > MAX_IMAGE {
        return None;
    }
    let body = native::body(src.abi(), src.image()).ok()?;
    let split = native::emission(body).ok()?;
    let (before, after) = body.split_at_checked(split)?;
    let operand = match after {
        [68, 1, 192, ..] => 192, // R8D
        [68, 1, 208, ..] => 210, // R10D
        [68, 1, 216, ..] => 219, // R11D
        _ => return None,
    };
    let mut c = Read { b: image, at: 0 };
    c.expect(&[243, 15, 30, 250])?;
    if src.abi() == Abi::SystemV {
        c.expect(&[72, 137, 249])?;
    }
    c.expect(&[49, 210, 139, 65, 20, 59, 65, 16])?;
    let preflight = c.branch(&[119])?;
    c.expect(&[72, 139, 81, 8])?;
    let pass = c.at;
    if preflight != pass {
        return None;
    }
    c.expect(&[49, 192, 69, 49, 201, 69, 49, 219])?;
    c.expect(&[68, 15, 182, 81, 24, 68, 59, 73, 20])?;
    let done = c.branch(&[15, 131])?;
    let head = c.at;
    c.expect(&[15, 174, 232, 76, 139, 1, 71, 15, 182, 4, 8])?;
    c.expect(before)?;
    c.expect(&[72, 133, 210])?;
    let count_only = c.branch(&[116])?;
    c.expect(&[69, 133, operand])?;
    let silent = c.branch(&[116])?;
    c.expect(&[59, 65, 16])?;
    let full = c.branch(&[115])?;
    c.expect(&[15, 174, 232, 68, 137, 12, 130])?;
    if [count_only, silent, full] != [c.at; 3] {
        return None;
    }
    c.expect(after)?;
    c.expect(&[65, 255, 193, 68, 59, 73, 20])?;
    if c.branch(&[15, 130])? != head || c.at != done {
        return None;
    }
    c.expect(&[72, 133, 210])?;
    let written = c.branch(&[117])?;
    c.expect(&[133, 192])?;
    let none = c.branch(&[116])?;
    c.expect(&[59, 65, 16])?;
    let short = c.branch(&[119])?;
    c.expect(&[72, 139, 81, 8, 72, 133, 210])?;
    if c.branch(&[15, 133])? != pass || c.at != short {
        return None;
    }
    c.expect(&[72, 15, 186, 232, 63, 195])?;
    if [written, none] != [c.at; 2] {
        return None;
    }
    c.expect(&[73, 193, 226, 32, 76, 9, 208, 195])?;
    (c.at == image.len()).then_some(())
}

#[derive(Debug)]
pub struct Checked<'a> {
    source: super::Checked<'a>,
    image: &'a [u8],
}

/// One chosen counting image plus a second, exact scatter image. Uses
/// the whole checked state map, including any unreachable representatives.
pub fn transfer<'a>(source: super::Checked<'a>, image: &'a [u8]) -> Result<Checked<'a>, Error> {
    if source.profile() != Profile::Ef01 {
        return Err(Error::Source);
    }
    layout(&source, image).ok_or(Error::Code)?;
    Ok(Checked { source, image })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observed {
    Written { next: u8, count: u32 },
    Short { needed: u32 },
}

impl<'a> Checked<'a> {
    pub fn source(&self) -> &super::Checked<'a> {
        &self.source
    }
    pub fn image(&self) -> &'a [u8] {
        self.image
    }

    /// Compare a submission against the receiver's mathematical table.
    /// State numbers here are logical states. The returned word uses
    /// machine representatives. No slot or high result bit is ignored.
    /// This observes final values, not the history of individual stores.
    pub fn observe(
        &self,
        state: u8,
        input: &[u8],
        before: &[u32],
        after: &[u32],
        word: u64,
    ) -> Result<Observed, Error> {
        if before.len() != after.len()
            || u32::try_from(before.len()).is_err()
            || u32::try_from(input.len()).is_err()
        {
            return Err(Error::Length);
        }
        self.source.encode(state).ok_or(Error::State)?;
        let t = Table::parse(self.source.table()).map_err(|_| Error::Source)?;
        let mut s = state;
        let mut n = 0usize;
        let mut mismatch = None;
        for (i, &b) in input.iter().enumerate() {
            let step = t.step(s, b).ok_or(Error::State)?;
            if step.event {
                if after.get(n) != Some(&(i as u32)) && mismatch.is_none() {
                    mismatch = Some(n)
                }
                n += 1;
            }
            s = step.next;
        }
        let (expected, decision, start) = if n > before.len() {
            (
                (1u64 << 63) | n as u64,
                Observed::Short { needed: n as u32 },
                0,
            )
        } else {
            if let Some(i) = mismatch {
                return Err(Error::Slot(i));
            }
            let carry = self.source.encode(s).ok_or(Error::State)?;
            (
                (u64::from(carry) << 32) | n as u64,
                Observed::Written {
                    next: s,
                    count: n as u32,
                },
                n,
            )
        };
        if word != expected {
            return Err(Error::Result);
        }
        if let Some(i) = before[start..]
            .iter()
            .zip(&after[start..])
            .position(|(a, b)| a != b)
        {
            return Err(Error::Slot(start + i));
        }
        Ok(decision)
    }
}
