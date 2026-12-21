//! Count equality on all prefixes from zero, or a concrete first difference.
//!
//! SC01 proves an observation with private state. It does not justify
//! translating arbitrary saved states. Use the separate SF01 rule for that.
//! The checker borrows exact inputs and never uses the search implementation.
mod search;

use super::{native, Abi, Table, Transition};
pub use search::{compare, Evidence};

pub const MAX_EVIDENCE: usize = 8 + 2 * (256 + 256);
pub const MAX_WORD: usize = 511;

/// A successful replay can be a disproof. Match on this value explicitly.
#[must_use]
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Finding {
    EqualCounts,
    Different {
        receiver_event: bool,
        program_event: bool,
    },
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Error {
    Table,
    Code,
    Format,
    NotClosed,
    NotFirstDifference,
    Search,
}

/// No public constructor. The finding applies to precisely these snapshots.
#[must_use]
#[derive(Debug)]
pub struct Observed<'a> {
    abi: Abi,
    image: &'a [u8],
    table: &'a [u8],
    evidence: &'a [u8],
    finding: Finding,
}

impl<'a> Observed<'a> {
    pub fn finding(&self) -> Finding {
        self.finding
    }
    pub fn abi(&self) -> Abi {
        self.abi
    }
    pub fn image(&self) -> &'a [u8] {
        self.image
    }
    pub fn table(&self) -> &'a [u8] {
        self.table
    }
    pub fn evidence(&self) -> &'a [u8] {
        self.evidence
    }
    pub fn word(&self) -> Option<&'a [u8]> {
        match self.finding {
            Finding::EqualCounts => None,
            Finding::Different { .. } => Some(&self.evidence[5..]),
        }
    }
}

type Colors = [Option<u8>; 256];

fn read_side(data: &[u8], states: usize) -> Result<Colors, Error> {
    if !data.starts_with(&[0, 0]) || !data.len().is_multiple_of(2) {
        return Err(Error::Format);
    }
    let mut out = [None; 256];
    let mut first = 0;
    for &[s, c] in data.as_chunks::<2>().0 {
        let i = usize::from(s);
        if i < first || i >= states {
            return Err(Error::Format);
        }
        first = i + 1;
        out[i] = Some(c);
    }
    Ok(out)
}

// Compare a live state's output row to the row of an abstract anchor.
// Any successor of a live vertex must also be live.
fn linked(
    spec: &Table<'_>,
    anchor: u8,
    left: &Colors,
    side: &Colors,
    row: [Transition; 256],
) -> Result<(), Error> {
    let policy = spec.row(anchor).ok_or(Error::Format)?;
    for (p, q) in policy.into_iter().zip(row) {
        let next = left[usize::from(p.next)].ok_or(Error::NotClosed)?;
        if p.event != q.event || side[usize::from(q.next)] != Some(next) {
            return Err(Error::NotClosed);
        }
    }
    Ok(())
}

fn equal(spec: &Table<'_>, body: &[u8], data: &[u8]) -> Result<Finding, Error> {
    let [last, nl, nr, lists @ ..] = data else {
        return Err(Error::Format);
    };
    let n = usize::from(*nl) + 1;
    let m = usize::from(*nr) + 1;
    if usize::from(*last) + 1 != spec.states() || lists.len() != 2 * (n + m) {
        return Err(Error::Format);
    }
    let (l, r) = lists.split_at(n * 2);
    let left = read_side(l, spec.states())?;
    let right = read_side(r, 256)?;
    let mut seen = [false; 256];
    for &c in right.iter().flatten() {
        let k = usize::from(c);
        if left[k] != Some(c) {
            return Err(Error::Format);
        }
        seen[k] = true;
    }
    for (i, &color) in left.iter().enumerate() {
        if let Some(c) = color {
            let k = usize::from(c);
            if k > i || !seen[k] {
                return Err(Error::Format);
            }
        }
    }
    for (i, &color) in left.iter().enumerate() {
        if let Some(c) = color {
            let row = spec.row(i as u8).ok_or(Error::Table)?;
            linked(spec, c, &left, &left, row)?;
        }
    }
    for (i, &color) in right.iter().enumerate() {
        if let Some(c) = color {
            let row = native::row(body, i as u8).map_err(|_| Error::Code)?;
            linked(spec, c, &left, &right, row)?;
        }
    }
    Ok(Finding::EqualCounts)
}

fn different(spec: &Table<'_>, body: &[u8], word: &[u8]) -> Result<Finding, Error> {
    if word.is_empty() || word.len() > spec.states() + 255 {
        return Err(Error::Format);
    }
    let (mut s, mut t) = (0, 0);
    for (i, &b) in word.iter().enumerate() {
        let j = usize::from(b);
        let p = spec.row(s).ok_or(Error::Table)?[j];
        let q = native::row(body, t).map_err(|_| Error::Code)?[j];
        if p.event != q.event {
            if i + 1 != word.len() {
                return Err(Error::NotFirstDifference);
            }
            return Ok(Finding::Different {
                receiver_event: p.event,
                program_event: q.event,
            });
        }
        (s, t) = (p.next, q.next);
    }
    Err(Error::NotFirstDifference)
}

/// Replay one supplied claim. A rejected claim settles neither side.
pub fn check<'a>(
    abi: Abi,
    image: &'a [u8],
    table: &'a [u8],
    evidence: &'a [u8],
) -> Result<Observed<'a>, Error> {
    let spec = Table::parse(table).map_err(|_| Error::Table)?;
    let body = native::body(abi, image).map_err(|_| Error::Code)?;
    let [b'S', tag, b'0', b'1', a, tail @ ..] = evidence else {
        return Err(Error::Format);
    };
    if *a != abi as u8 || evidence.len() > MAX_EVIDENCE {
        return Err(Error::Format);
    }
    let finding = match tag {
        b'C' => equal(&spec, body, tail)?,
        b'D' => different(&spec, body, tail)?,
        _ => return Err(Error::Format),
    };
    Ok(Observed {
        abi,
        image,
        table,
        evidence,
        finding,
    })
}
