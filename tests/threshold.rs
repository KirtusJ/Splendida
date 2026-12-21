use splendida::sp01;
use splendida::threshold::{alternatives, prove, Abi, Abi::*, Failure::*, Rule, Rule::*};
use std::collections::{BTreeMap, BTreeSet};

const CONVENTIONS: [(Abi, Abi, u8); 2] = [(SystemV, Win64, 0xff), (Win64, SystemV, 0xf9)];

fn multiplicity(k: u32) -> usize {
    match k {
        0..=126 | 0xffff_ff80..=0xffff_fffe => 6,
        127 => 4,
        0xffff_ff7f => 5,
        0xffff_ffff => 2,
        _ => 3,
    }
}

// Construct the wire forms in test code. The expected values below come
// from inclusive bounds, not from either the proof or its visitor.
fn bodies(r: u8, short: bool, c: u32) -> [(Rule, Vec<u8>); 3] {
    let cmp = if short {
        vec![0x83, r, c as u8]
    } else {
        let [a, b, d, e] = c.to_le_bytes();
        vec![0x81, r, a, b, d, e]
    };
    let set = |op| [&[0x31, 0xc0][..], &cmp, &[0x0f, op, 0xc0, 0xc3]].concat();
    [
        (Inclusive, set(0x96)),
        (Below, set(0x92)),
        (
            BorrowNegate,
            [&cmp[..], &[0x19, 0xc0, 0xf7, 0xd8, 0xc3]].concat(),
        ),
    ]
}

#[test]
fn all_short_words_and_their_wide_equivalents() {
    let mut cases: Vec<_> = (0..=255u32)
        .map(|b| if b <= 127 { b } else { u32::MAX - (255 - b) })
        .collect();
    cases.extend([
        128,
        129,
        255,
        256,
        0x0102_0304,
        0x8000_0000,
        0xffff_ff7e,
        0xffff_ff7f,
    ]);
    for (selected, other, r) in CONVENTIONS {
        for (i, c) in cases.iter().copied().enumerate() {
            for short in [false, true] {
                if short && i >= 256 {
                    continue;
                }
                for (rule, body) in bodies(r, short, c) {
                    let limit = match rule {
                        Inclusive => Some(c),
                        _ => c.checked_sub(1),
                    };
                    assert_eq!(
                        prove(other, c, &body).unwrap_err(),
                        WrongConvention { found: selected }
                    );
                    if selected == Win64 {
                        let packet = [&b"SP01"[..], &c.to_le_bytes(), &body].concat();
                        assert_eq!(sp01::review(&packet).unwrap_err(), sp01::Failure::Outside);
                    }
                    let Some(k) = limit else {
                        for q in [0, 10, 127, u32::MAX] {
                            assert_eq!(
                                prove(selected, q, &body).unwrap_err(),
                                Mismatch {
                                    x: 0,
                                    actual: false,
                                    expected: true
                                }
                            );
                        }
                        continue;
                    };
                    let proof = prove(selected, k, &body).unwrap();
                    assert!(std::ptr::eq(proof.source(), &body[..]));
                    assert_eq!(
                        (proof.abi(), proof.limit(), proof.rule()),
                        (selected, k, rule)
                    );
                    let mut choices = BTreeMap::new();
                    alternatives(selected, k, |r, source| {
                        assert!(choices.insert(source.to_owned(), r).is_none());
                    });
                    assert_eq!(choices.len(), multiplicity(k));
                    assert_eq!(choices.get(&body), Some(&rule));
                    for q in [0, 10, u32::MAX, k ^ 1] {
                        if q != k {
                            assert_eq!(
                                prove(selected, q, &body).unwrap_err(),
                                Mismatch {
                                    x: k.min(q) + 1,
                                    actual: k > q,
                                    expected: q > k
                                }
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn convention_is_structural_even_for_constants() {
    for (selected, other, r) in CONVENTIONS {
        for k in [0, u32::MAX] {
            let mut bytes = BTreeSet::new();
            for short in [false, true] {
                for (rule, body) in bodies(r, short, k) {
                    if (k == 0) != (rule == Inclusive) {
                        assert_eq!(
                            prove(other, u32::MAX, &body).unwrap_err(),
                            WrongConvention { found: selected }
                        );
                        assert!(bytes.insert(body));
                    }
                }
            }
            assert_eq!(bytes.len(), if k == 0 { 4 } else { 2 });
        }
    }
}

#[test]
fn exhaustive_modrm_and_width_boundary() {
    for (selected, other, r) in CONVENTIONS {
        for m in 0..=255 {
            for short in [false, true] {
                for (rule, body) in bodies(m, short, 10) {
                    let k = if rule == Inclusive { 10 } else { 9 };
                    let answer = prove(selected, k, &body);
                    if m == r {
                        assert_eq!(answer.unwrap().rule(), rule);
                    } else if m == 0xff || m == 0xf9 {
                        assert_eq!(answer.unwrap_err(), WrongConvention { found: other });
                    } else {
                        assert_eq!(answer.unwrap_err(), Outside);
                    }
                    let mut extra = body;
                    extra.push(0);
                    assert_eq!(prove(selected, k, &extra).unwrap_err(), Outside);
                }
            }
        }
    }
}
