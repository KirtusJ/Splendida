use splendida::{
    cascade::{check, Error, Inputs},
    fold::{self, Abi},
};

const ESC: &[u8] = include_bytes!("../examples/cascade/escape.ft01");
const LOW: &[u8] = include_bytes!("../examples/cascade/clear.ft01");
const HIGH: &[u8] = include_bytes!("../examples/cascade/raised.ft01");
const SPANS: &[u8] = include_bytes!("../examples/cascade/spans.ft01");
const PROOF: &[u8] = include_bytes!("../examples/cascade/spans.fc01");
const FRAMES: Inputs = Inputs {
    left: ESC,
    clear: LOW,
    raised: HIGH,
};

fn single(next: &[u8], bit: &[u8]) -> Vec<u8> {
    assert_eq!(next.len(), bit.len());
    let mut raw = b"FT01".to_vec();
    raw.push((next.len() - 1) as u8);
    for (&s, &v) in next.iter().zip(bit) {
        raw.extend_from_slice(&[255, s, v]);
    }
    raw
}
fn cert(m: usize, n: usize, k: usize, labels: &[u8]) -> Vec<u8> {
    let mut p = b"FC01".to_vec();
    p.extend_from_slice(&[(m - 1) as u8, (n - 1) as u8, (k - 1) as u8]);
    p.extend_from_slice(labels);
    p
}

#[test]
fn all_mapping_substitutions() {
    let q = check(FRAMES, SPANS, PROOF).unwrap();
    assert_eq!(q.inputs().raised, HIGH);
    assert_eq!(q.target(), SPANS);
    assert_eq!(q.proof(), PROOF);
    assert_eq!(q.pairs(0).collect::<Vec<_>>(), [(0, 0), (1, 0)]);
    assert_eq!(q.pairs(9).collect::<Vec<_>>(), [(1, 4), (1, 5)]);
    assert_eq!(q.pairs(10).count(), 0);
    assert_eq!(q.class(2, 0), None);
    assert_eq!(q.class(0, 6), None);
    for i in 0..PROOF.len() {
        assert!(check(FRAMES, SPANS, &PROOF[..i]).is_err());
        for delta in 1..=255 {
            let mut p = PROOF.to_vec();
            p[i] ^= delta;
            assert!(check(FRAMES, SPANS, &p).is_err(), "{p:?}");
        }
    }
    let mut trailing = PROOF.to_vec();
    trailing.push(0);
    assert!(check(FRAMES, SPANS, &trailing).is_err());
    for src in [ESC, LOW, HIGH, SPANS] {
        for cut in 0..src.len() {
            let mut i = FRAMES;
            let mut t = SPANS;
            if src == ESC {
                i.left = &src[..cut]
            } else if src == LOW {
                i.clear = &src[..cut]
            } else if src == HIGH {
                i.raised = &src[..cut]
            } else {
                t = &src[..cut]
            }
            assert_eq!(check(i, t, PROOF).unwrap_err(), Error::Table)
        }
    }
    assert_eq!(
        check(
            Inputs {
                raised: ESC,
                ..FRAMES
            },
            SPANS,
            PROOF
        )
        .unwrap_err(),
        Error::Modes
    );
    assert!(matches!(
        check(
            Inputs {
                clear: HIGH,
                raised: LOW,
                ..FRAMES
            },
            SPANS,
            PROOF
        ),
        Err(Error::Disagreement { .. })
    ));
}

#[test]
fn transitions_even_on_unreachable_pairs() {
    let left = single(&[0, 1], &[0, 1]);
    let off = single(&[0], &[0]);
    let on = single(&[0], &[1]);
    let src = Inputs {
        left: &left,
        clear: &off,
        raised: &on,
    };
    let all = check(src, &off, &cert(2, 1, 1, &[0, 0])).unwrap_err();
    // State 1 is unreachable from reset. Its event remains observable on resume.
    assert!(matches!(
        all,
        Error::Disagreement {
            left: 1,
            right: 0,
            byte: 0,
            ..
        }
    ));
    let src = Inputs {
        raised: &off,
        ..src
    };
    assert_eq!(
        check(src, &left, &cert(2, 1, 2, &[0, 0])).unwrap_err(),
        Error::Uncovered(1)
    );
    assert_eq!(
        check(src, &left, &cert(2, 1, 2, &[1, 0])).unwrap_err(),
        Error::Initial
    );
    let wrong = single(&[0, 1], &[0, 1]);
    let left = single(&[1, 2, 0], &[0, 0, 1]);
    let src = Inputs {
        left: &left,
        clear: &off,
        raised: &on,
    };
    // All immediate bits agree. The quotient would never reach class 1.
    assert!(matches!(check(src,&wrong,&cert(3,1,2,&[0,0,1])),
    Err(Error::Disagreement{left:1,expected,observed,..}) if expected.event==observed.event && expected.next!=observed.next));
}

#[test]
fn cap_and_byte_255() {
    let byte = (0..=255).collect::<Vec<u8>>();
    let target = single(&byte, &[0; 256]);
    let left = single(&[0], &[0]);
    let s = Inputs {
        left: &left,
        clear: &target,
        raised: &target,
    };
    let map = cert(1, 256, 256, &byte);
    let q = check(s, &target, &map).unwrap();
    assert_eq!(q.class(0, 255), Some(255));
    let mut beyond = single(&[0, 0], &[0, 0]);
    assert_eq!(
        check(Inputs { left: &beyond, ..s }, &target, &map).unwrap_err(),
        Error::Capacity
    );
    beyond.clear();
    assert_eq!(
        check(Inputs { left: &beyond, ..s }, &target, &map).unwrap_err(),
        Error::Table
    );
}

#[test]
fn join_does_not_identify_a_hidden_component() {
    let t = include_bytes!("../examples/fold/crlf.ft01");
    let proof = fold::check(
        Abi::SystemV,
        include_bytes!("../examples/fold/mask-sysv.bin"),
        t,
        include_bytes!("../examples/fold/mask-sysv.sf01"),
    )
    .unwrap();
    let left = single(&[0], &[0]);
    let s = Inputs {
        left: &left,
        clear: t,
        raised: t,
    };
    let w = cert(1, 2, 2, &[0, 1]);
    let q = check(s, t, &w).unwrap();
    let b = q.bind(&proof).unwrap();
    assert_eq!(b.seed(0, 1), Some(255));
    assert_eq!(b.unique_pair(255), Some((0, 1)));
    assert_eq!(b.unique_pair(1), None);
    assert_eq!(b.seed(1, 0), None);
    let w2 = cert(2, 2, 2, &[0, 1, 0, 1]);
    let q2 = check(Inputs { left: ESC, ..s }, t, &w2).unwrap();
    let b2 = q2.bind(&proof).unwrap();
    assert_eq!(b2.seed(1, 1), Some(255));
    assert_eq!(b2.unique_pair(255), None);
    assert_eq!(b2.native().table(), b2.quotient().target());
    let mut alter = t.to_vec();
    let i = alter
        .chunks(1)
        .enumerate()
        .skip(5)
        .step_by(3)
        .find(|(_, x)| x[0] == 10)
        .unwrap()
        .0;
    alter[i] = 11;
    let q3 = check(
        Inputs {
            left: &left,
            clear: &alter,
            raised: &alter,
        },
        &alter,
        &w,
    )
    .unwrap();
    assert_eq!(q3.bind(&proof).unwrap_err(), Error::Target);
}
