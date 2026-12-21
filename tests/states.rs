use splendida::states::{check, prove, Error, MAX_EVIDENCE};
use std::collections::BTreeSet;

type Edge = (u8, u8);

fn spec(rows: &[[Edge; 2]]) -> Vec<u8> {
    let mut bytes = b"FT01".to_vec();
    bytes.push(rows.len() as u8 - 1);
    for &[a, b] in rows {
        if a != b {
            bytes.extend_from_slice(&[0, a.0, a.1]);
        }
        bytes.extend_from_slice(&[255, b.0, b.1]);
    }
    bytes
}

/// Independent small-alphabet reference. Enumerate all test words up to
/// the number of states. Collect endpoints by exact length and count.
fn direct(rows: &[[Edge; 2]]) -> usize {
    let n = rows.len();
    let answers: Vec<_> = (0..n)
        .map(|s| {
            let mut signature = Vec::new();
            for width in 1..=n {
                for bits in 0usize..1 << width {
                    let (mut state, mut sum) = (s, 0u8);
                    for j in 0..width {
                        let (q, e) = rows[state][(bits >> j) & 1];
                        state = q as usize;
                        sum += e;
                    }
                    signature.push(sum);
                }
            }
            signature
        })
        .collect();
    let mut layer = BTreeSet::from([(0usize, 0u8)]);
    let mut largest = 1;
    for depth in 1..=16 {
        let mut next = BTreeSet::new();
        for &(s, n) in &layer {
            for (q, e) in rows[s] {
                next.insert((usize::from(q), n + e));
            }
        }
        for k in 0..=depth {
            let keys: BTreeSet<_> = next
                .iter()
                .filter(|x| x.1 == k)
                .map(|x| &answers[x.0])
                .collect();
            largest = largest.max(keys.len());
        }
        layer = next;
    }
    largest
}

fn compare(rows: &[[Edge; 2]]) {
    let table = spec(rows);
    let expected = direct(rows);
    let witness = prove(&table).unwrap();
    let claim = check(&table, witness.as_bytes(), 1).unwrap();
    assert_eq!(
        claim.verified_lower_bound() as usize,
        expected,
        "policy {rows:?}"
    );
    assert_eq!(claim.table(), table.as_slice());
    assert_eq!(claim.certificate(), witness.as_bytes());
}

#[test]
fn all_binary_two_state_transducers() {
    for mut bits in 0..256u16 {
        let mut rows = [[(0, 0); 2]; 2];
        for row in &mut rows {
            for pair in row {
                *pair = (((bits >> 1) & 1) as u8, (bits & 1) as u8);
                bits >>= 2;
            }
        }
        compare(&rows);
    }
}

#[test]
fn sampled_larger_transducers() {
    let mut x = 61841435u32;
    for k in 3..=5 {
        let mut rows = vec![[(0, 0); 2]; k];
        for _ in 0..96 {
            for row in &mut rows {
                for edge in row {
                    x = x.wrapping_mul(1664525).wrapping_add(1013904223);
                    *edge = (((x >> 15) % (k as u32)) as u8, (x >> 31) as u8);
                }
            }
            compare(&rows);
        }
    }
}

#[test]
fn feedback_reduces_two_states_to_one() {
    // Count alternating 0 and nonzero arrivals starting with 0. Ordinary
    // control must remember which is due. Total parity already says so.
    let table = spec(&[[(1, 1), (0, 0)], [(1, 0), (0, 1)]]);
    let witness = prove(&table).unwrap();
    let data = witness.as_bytes();
    assert_eq!(check(&table, data, 1).unwrap().verified_lower_bound(), 1);
    assert_eq!(
        check(&table, data, 2).unwrap_err(),
        Error::Insufficient {
            proved: 1,
            required: 2
        }
    );
    let mut forced = b"SL01\x02\x01\x01\0\x01\x01\0".to_vec();
    assert_eq!(
        check(&table, &forced, 2).unwrap_err(),
        Error::UnequalCount { index: 1 }
    );
    forced[8] = 0;
    assert_eq!(
        check(&table, &forced, 2).unwrap_err(),
        Error::Collision {
            first: 0,
            second: 1
        }
    );
    let mut tally = 0u8;
    for b in [0, 0, 0, 1, 1, 0, 1, 0] {
        tally += u8::from(tally % 2 == b);
    }
    assert_eq!(tally, 5);
}

#[test]
fn longest_cut_and_legal_input_domain() {
    let mut rows: Vec<_> = (0..16u8)
        .map(|s| [(0, u8::from(s == 15)), ((s + 1) % 16, 0)])
        .collect();
    let t = spec(&rows);
    let proposed = prove(&t).unwrap();
    let raw = proposed.as_bytes();
    let v = check(&t, raw, 16).unwrap();
    assert_eq!(
        (v.verified_lower_bound(), v.offset(), v.reported()),
        (16, 15, 0)
    );
    for n in 0..raw.len() {
        assert!(check(&t, &raw[..n], 16).is_err())
    }
    let mut dirty = raw.to_vec();
    dirty.push(0);
    assert_eq!(check(&t, &dirty, 16).unwrap_err(), Error::Malformed);
    for n in [0, 17, 255] {
        assert_eq!(check(&t, raw, n).unwrap_err(), Error::InvalidMinimum)
    }
    // Replace 15-byte histories with 16-byte histories by prepending a
    // neutral zero. Pad each test to 16 by trailing non-event bytes.
    let mut wide = b"SL01\x10\x10\x0f".to_vec();
    for row in raw[7..7 + 15 * 16].as_chunks::<15>().0 {
        wide.push(0);
        wide.extend_from_slice(row);
    }
    for k in 0..15 {
        wide.push(16);
        wide.extend((0..16).map(|i| u8::from(i != k)));
    }
    assert_eq!(wide.len(), MAX_EVIDENCE);
    assert_eq!(check(&t, &wide, 16).unwrap().verified_lower_bound(), 16);
    wide.push(0);
    assert_eq!(check(&t, &wide, 16).unwrap_err(), Error::Malformed);
    rows.push([(16, 0); 2]);
    let larger = spec(&rows);
    assert_eq!(prove(&larger).unwrap_err(), Error::SearchScope);
    assert_eq!(check(&larger, raw, 16).unwrap().verified_lower_bound(), 16);
}

#[test]
fn altered_receiver_can_merge_rows() {
    let original = spec(&[[(0, 0), (1, 0)], [(0, 1), (1, 0)]]);
    let changed = spec(&[[(0, 0), (1, 0)], [(0, 0), (1, 0)]]);
    let proof = prove(&original).unwrap();
    check(&original, proof.as_bytes(), 2).unwrap();
    assert!(matches!(
        check(&changed, proof.as_bytes(), 2),
        Err(Error::Collision { .. })
    ));
    assert_eq!(
        check(&changed[..5], proof.as_bytes(), 1).unwrap_err(),
        Error::Table
    );
}

#[test]
fn late_cut_needs_two_despite_shallow_one() {
    let t = include_bytes!("../examples/states/late.ft01");
    let policy = splendida::fold::Table::parse(t).unwrap();
    let raw = include_bytes!("../examples/states/late.sl01");
    assert_eq!(prove(t).unwrap().as_bytes(), raw);
    let claim = check(t, raw, 1).unwrap();
    assert_eq!(claim.verified_lower_bound(), 1);
    assert_eq!(claim.policy_upper_bound(), 10);
    assert!(claim.exact_minimum().is_none());
    let mut totals = [0; 2];
    let mut controls = [0; 2];
    for d in 1usize..=250 {
        for i in 0..2 {
            let step = policy.step(controls[i], i as u8).unwrap();
            for byte in 0..=255 {
                if d != 1 || (byte != 0) == (i != 0) {
                    let test = policy.step(controls[i], byte).unwrap();
                    assert_eq!((test.next, test.event), (step.next, step.event));
                }
            }
            controls[i] = step.next;
            totals[i] += usize::from(step.event);
        }
        let k = d - 1;
        assert_eq!(totals, [k / 4, 1 + k.div_ceil(5)]);
        if d < 21 {
            assert_ne!(totals[0], totals[1]);
        }
        if d == 21 {
            assert_eq!(totals, [5, 5]);
        }
        if d == 22 {
            assert_eq!(totals, [5, 6]);
        }
    }
}

#[test]
fn exact_retains_both_inputs() {
    let t = include_bytes!("../examples/states/unicode.ft01");
    let cert = include_bytes!("../examples/states/unicode.sl01");
    let exact = check(t, cert, 1).unwrap().exact_minimum().unwrap();
    assert_eq!(exact.count(), 8);
    assert_eq!(exact.evidence().table(), t);
    assert_eq!(exact.evidence().certificate(), cert);
}
