//! When may a stream keep only the first byte of every ordinary run?
//!
//! The observation is (final state, event count) for every starting state.
//! A special byte is always kept. Ordinary bytes need not have identical
//! meanings. After *any* ordinary byte, the entire ordinary alphabet must
//! be silent and leave that successor alone.
mod triplet;
pub use triplet::Triplet;

use super::Table;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Table,
    Alphabet,
    /// From start, [first] and [first, second] must agree. The first reaches
    /// via. The second reaches end with one additional bit of observation.
    Pair {
        start: u8,
        first: u8,
        second: u8,
        via: u8,
        end: u8,
        extra: bool,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Alphabet([u64; 4]);
impl Alphabet {
    fn insert(&mut self, x: u8) {
        self.0[usize::from(x >> 6)] |= 1u64 << (x & 63);
    }
    fn has(self, x: u8) -> bool {
        self.0[usize::from(x >> 6)] & (1u64 << (x & 63)) != 0
    }
}

/// A shortest list of protected symbols, ordered by byte value. There can
/// be ties. A nonempty ordinary class with lowest first byte wins ties.
#[derive(Debug)]
pub struct Selection {
    bytes: [u8; 256],
    len: usize,
}
impl Selection {
    pub fn special(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// Construct a minimum-cardinality protection set for the first-byte rule.
/// One bit per state. Two 8 KiB matrices irrespective of policy size.
/// No subset search. This optimizes alphabet size, independent of frequency.
pub fn minimum(policy: &[u8]) -> Result<Selection, Error> {
    let table = Table::parse(policy).map_err(|_| Error::Table)?;
    let mut image = [Alphabet([0; 4]); 256];
    let mut fixed = image;
    for s in 0..table.states() {
        let state = u8::try_from(s).map_err(|_| Error::Table)?;
        let row = table.row(state).ok_or(Error::Table)?;
        for (x, entry) in row.iter().enumerate() {
            image[x].insert(entry.next);
            if entry.next == state && !entry.event {
                fixed[x].insert(state)
            }
        }
    }
    // An eligible column fixes its image silently. Two eligible columns
    // can coexist exactly when their images coincide.
    let mut best = None;
    let mut size = 0;
    for i in 0..256 {
        if image[i] != fixed[i] {
            continue;
        }
        let count = (0..256)
            .filter(|&j| image[i] == image[j] && image[j] == fixed[j])
            .count();
        if count > size {
            size = count;
            best = Some(image[i]);
        }
    }
    let mut selected = Selection {
        bytes: [0; 256],
        len: 0,
    };
    for x in 0..=255u8 {
        let i = usize::from(x);
        if Some(image[i]) != best || image[i] != fixed[i] {
            selected.bytes[selected.len] = x;
            selected.len += 1;
        }
    }
    // Recheck admissibility using row images and concrete successor steps.
    Contraction::derive(policy, selected.special())?;
    Ok(selected)
}

/// An immutable, policy-bound permission to contract homogeneous runs of
/// ordinary-class membership. It does not grant permission to run code.
#[derive(Debug)]
pub struct Contraction<'a> {
    policy: &'a [u8],
    marked: Alphabet,
}

impl<'a> Contraction<'a> {
    /// Special bytes must be listed once in strictly increasing order.
    /// Each state is decoded at most twice. The second pass needs only
    /// rows in the image of an ordinary transition, including self-loops.
    pub fn derive(policy: &'a [u8], special: &[u8]) -> Result<Self, Error> {
        if special.len() > 256 || special.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(Error::Alphabet);
        }
        let mut marked = Alphabet([0; 4]);
        for &x in special {
            marked.insert(x);
        }
        let table = Table::parse(policy).map_err(|_| Error::Table)?;
        let mut image = [None; 256];
        for n in 0..table.states() {
            let start = u8::try_from(n).map_err(|_| Error::Table)?;
            let row = table.row(start).ok_or(Error::Table)?;
            for (byte, step) in (0..=255u8).zip(row) {
                if !marked.has(byte) {
                    image[usize::from(step.next)].get_or_insert((start, byte));
                }
            }
        }
        for (via, cause) in (0..=255u8).zip(image) {
            let Some((start, first)) = cause else {
                continue;
            };
            let row = table.row(via).ok_or(Error::Table)?;
            for (second, t) in (0..=255u8).zip(row) {
                if !marked.has(second) && (t.next != via || t.event) {
                    return Err(Error::Pair {
                        start,
                        first,
                        second,
                        via,
                        end: t.next,
                        extra: t.event,
                    });
                }
            }
        }
        Ok(Self { policy, marked })
    }

    pub fn policy(&self) -> &'a [u8] {
        self.policy
    }
    pub fn special(&self, byte: u8) -> bool {
        self.marked.has(byte)
    }

    /// Keep original bytes, in order. The first byte of a nonempty slice
    /// always survives. A caller may restart at any chunk boundary.
    pub fn reduce<'b>(&self, input: &'b [u8]) -> impl Iterator<Item = u8> + 'b {
        let mut first = true;
        let marked = self.marked;
        input.iter().copied().filter(move |&x| {
            let special = marked.has(x);
            let keep = first || special;
            first = special;
            keep
        })
    }

    /// Each checked segment may use identity or the complete contraction.
    /// Check boundary alignment separately when verifying multiple segments.
    pub fn check(&self, original: &[u8], candidate: &[u8]) -> bool {
        original == candidate || self.reduce(original).eq(candidate.iter().copied())
    }
}
