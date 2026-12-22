//! Exact word-at-a-time recognition for three protected byte values.
//!
//! The untrusted side may choose its own instruction set and reducer. The
//! checker only needs the original bytes, the proposed bytes and the policy.
use super::{Contraction, Error};

/// A specialization of a verified first-byte law. No executable authority.
#[derive(Debug)]
pub struct Triplet<'p> {
    law: Contraction<'p>,
    splat: [u64; 3],
}

impl<'p> Triplet<'p> {
    /// The three protected symbols must be distinct and in increasing order.
    pub fn derive(policy: &'p [u8], special: [u8; 3]) -> Result<Self, Error> {
        let law = Contraction::derive(policy, &special)?;
        let splat = special.map(|x| u64::from_le_bytes([x; 8]));
        Ok(Self { law, splat })
    }

    pub fn law(&self) -> &Contraction<'p> {
        &self.law
    }

    /// Accept exactly identity or one complete first-byte reduction. A word
    /// boundary within this call does not restart an ordinary run. Starting
    /// another call permits a fresh segment, just as in Contraction::check.
    #[inline]
    pub fn check(&self, original: &[u8], candidate: &[u8]) -> bool {
        if candidate.len() >= original.len() {
            return original == candidate;
        }
        let (blocks, tail) = original.as_chunks::<64>();
        let mut remaining = candidate;
        let mut fresh = true;
        for block in blocks {
            let marks = classify(block, self.splat);
            // Carry the previous *classification*, not the previous keep bit.
            let keep = marks | (marks << 1) | u64::from(fresh);
            fresh = marks >> 63 != 0;
            let n = keep.count_ones() as usize;
            let Some((part, rest)) = remaining.split_at_checked(n) else {
                return false;
            };
            if !matches(block, keep, part) {
                return false;
            }
            remaining = rest;
        }
        let mut expected = remaining.iter().copied();
        for &x in tail {
            let special = self.law.special(x);
            if (special || fresh) && expected.next() != Some(x) {
                return false;
            }
            fresh = special;
        }
        expected.next().is_none()
    }
}

#[inline]
fn hits(x: u64) -> u64 {
    // Clear each high bit, so the addition never carries into another
    // byte. The unmodified high bit rules out 0x80 as a match.
    const LOW: u64 = 0x7f7f_7f7f_7f7f_7f7f;
    !(((x & LOW) + LOW) | x | LOW)
}

#[inline]
fn classify(line: &[u8; 64], [a, b, c]: [u64; 3]) -> u64 {
    let mut m = 0;
    for (i, chunk) in line.as_chunks::<8>().0.iter().enumerate() {
        let w = u64::from_le_bytes(*chunk);
        let t = hits(w ^ a) | hits(w ^ b) | hits(w ^ c);
        let lane = (t >> 7).wrapping_mul(0x0102_0408_1020_4080) >> 56;
        m |= lane << (8 * i);
    }
    m
}

#[inline]
fn matches(src: &[u8; 64], mut keep: u64, part: &[u8]) -> bool {
    // part.len() is the population of keep. Recheck exhaustion explicitly
    // so that this routine cannot accept a prefix as a complete projection.
    if keep == u64::MAX {
        return src == part;
    }
    let mut difference = 0;
    for &byte in part {
        if keep == 0 {
            return false;
        }
        let pos = keep.trailing_zeros() as usize;
        difference |= byte ^ src[pos];
        keep &= keep - 1;
    }
    keep == 0 && difference == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn all_lanes_and_values() {
        for symbols in [[0, 1, 255], [34, 58, 92], [127, 128, 129]] {
            let splat = symbols.map(|x| u64::from_le_bytes([x; 8]));
            let mut src = core::array::from_fn(|j| symbols[j % 3] ^ (j as u8 & 1));
            for i in 0..64 {
                for x in 0..=255u8 {
                    src[i] = x;
                    let want = src.iter().enumerate().fold(0u64, |mask, (j, v)| {
                        mask | (u64::from(symbols.contains(v)) << j)
                    });
                    assert_eq!(classify(&src, splat), want);
                }
            }
        }
    }

    #[test]
    fn every_bit_layout_in_one_octet() {
        for x in 0..=255u8 {
            for flags in 0..=255u8 {
                let w = u64::from_le_bytes(core::array::from_fn(|j| {
                    if (flags >> j) & 1 != 0 {
                        x
                    } else {
                        x ^ 1
                    }
                }));
                let result = hits(w ^ u64::from_le_bytes([x; 8]));
                assert_eq!(
                    (result >> 7).wrapping_mul(0x0102_0408_1020_4080) >> 56,
                    u64::from(flags)
                );
            }
        }
    }
}
