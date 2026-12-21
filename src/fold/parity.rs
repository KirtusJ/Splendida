//! Standalone block summarization for three-state toggle/escape counters.
//!
//! Bind all 768 transitions before use. No vector ISA, native program,
//! byte classification supplied by the producer, or new wire format.
use super::Table;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Policy,
    Roles,
    Transition { state: u8, byte: u8 },
    Seed,
}

/// States are outside (0), inside (1) and awaiting one escaped byte (2).
/// The three marker bytes can be chosen independently for each policy.
#[derive(Debug, Clone, Copy)]
pub struct Rule {
    toggle: u8,
    marker: u8,
    escape: u8,
}

impl Rule {
    /// The rule is a complete, owned specialization of a particular policy.
    /// A different input policy requires a new binding.
    pub fn bind(data: &[u8], toggle: u8, marker: u8, escape: u8) -> Result<Self, Error> {
        if toggle == marker || marker == escape || toggle == escape {
            return Err(Error::Roles);
        }
        let policy = Table::parse(data).map_err(|_| Error::Policy)?;
        if policy.states() != 3 {
            return Err(Error::Policy);
        }
        let rule = Self {
            toggle,
            marker,
            escape,
        };
        for state in 0..3 {
            let row = policy.row(state).ok_or(Error::Policy)?;
            for byte in 0..=255 {
                let cell = row[usize::from(byte)];
                if (cell.next, cell.event) != rule.step(state, byte) {
                    return Err(Error::Transition { state, byte });
                }
            }
        }
        Ok(rule)
    }

    fn step(self, s: u8, b: u8) -> (u8, bool) {
        match s {
            0 => (u8::from(b == self.toggle), b == self.marker),
            1 if b == self.toggle => (0, false),
            1 if b == self.escape => (2, false),
            _ => (1, false),
        }
    }

    fn scalar(self, mut s: u8, bytes: &[u8]) -> (u8, usize) {
        let mut count = 0;
        for &b in bytes {
            let (next, emit) = self.step(s, b);
            s = next;
            count += usize::from(emit);
        }
        (s, count)
    }

    fn block(self, s: u8, bytes: &[u8; 64]) -> (u8, usize) {
        let mut toggles = 0;
        let mut markers = 0;
        for (i, chunk) in bytes.as_chunks::<8>().0.iter().enumerate() {
            let word = u64::from_le_bytes(*chunk);
            if lanes(word, self.escape) != 0 {
                return self.scalar(s, bytes);
            }
            toggles |= lanes(word, self.toggle) << (8 * i);
            markers |= lanes(word, self.marker) << (8 * i);
        }
        // An incoming escape consumes lane zero. It cannot change phase
        // or emit. No escape can be pending at the end of a fast block.
        let live = !u64::from(s == 2);
        let partial = prefix(toggles & live);
        let inside = if s == 0 { partial } else { !partial };
        (
            (inside >> 63) as u8,
            (markers & live & !inside).count_ones() as usize,
        )
    }

    /// Return the final state and total events over this slice. The empty
    /// input preserves even the pending-escape state. At most one event
    /// can occur per byte, so every partial sum fits in usize.
    pub fn run(self, seed: u8, bytes: &[u8]) -> Result<(u8, usize), Error> {
        if seed > 2 {
            return Err(Error::Seed);
        }
        let mut s = seed;
        let mut total = 0;
        let (words, tail) = bytes.as_chunks::<64>();
        for block in words {
            let (next, n) = self.block(s, block);
            s = next;
            total += n;
        }
        let (next, n) = self.scalar(s, tail);
        Ok((next, total + n))
    }
}

#[inline]
fn prefix(mut q: u64) -> u64 {
    q ^= q << 1;
    q ^= q << 2;
    q ^= q << 4;
    q ^= q << 8;
    q ^= q << 16;
    q ^ (q << 32)
}

#[inline]
fn lanes(word: u64, byte: u8) -> u64 {
    // A set high bit reports equality. Clearing the high bits before
    // adding 127 prevents carries between lanes. Include the original
    // high bit so 0x80 cannot masquerade as zero.
    const LOW: u64 = 0x7f7f_7f7f_7f7f_7f7f;
    let x = word ^ u64::from_le_bytes([byte; 8]);
    let flags = !(((x & LOW) + LOW) | x | LOW) >> 7;
    // The eight single bits land in separate positions of byte seven.
    flags.wrapping_mul(0x0102_0408_1020_4080) >> 56
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn lane_order_and_neighbors() {
        for byte in 0..=255u8 {
            for set in 0..256 {
                let word =
                    core::array::from_fn(|i| if set >> i & 1 == 1 { byte } else { byte ^ 1 });
                assert_eq!(lanes(u64::from_le_bytes(word), byte), set);
            }
            let mut input = [byte; 8];
            for i in 0..8 {
                for other in 0..=255u8 {
                    input[i] = other;
                    assert_eq!(
                        lanes(u64::from_le_bytes(input), byte),
                        255 ^ (u64::from(byte != other) << i)
                    );
                }
                input[i] = byte;
            }
        }
    }

    #[test]
    fn inverse_at_word_boundaries() {
        for i in 0..64 {
            let q = 1u64 << i;
            assert_eq!(prefix(q), u64::MAX << i);
        }
        assert_eq!(prefix(u64::MAX), 0x5555_5555_5555_5555);
    }
}
