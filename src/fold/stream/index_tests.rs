extern crate std;

#[test]
fn kernel_fixture_bytes() {
    let input = include_bytes!("../../../tests/data/members.reference");
    let (policy, expected) = input.split_at(38);
    let map = Map::derive(&Table::parse(policy).unwrap()).unwrap();
    assert_eq!(map.class, &expected[..256]);
    assert_eq!(map.cells, &expected[256..]);
}
use super::*;
use crate::fold::{check, Abi};
use std::vec::Vec;

fn policy(n: u8, m: u8) -> Vec<u8> {
    let mut t = b"FT01".to_vec();
    t.push(n - 1);
    for q in 0..n {
        for k in 0..m {
            t.extend([if k + 1 == m { 255 } else { k }, (k + q) % n, k / n]);
        }
    }
    t
}

#[test]
fn capacities_and_both_fields() {
    assert_eq!(core::mem::size_of::<Map>(), 512);
    let over = policy(17, 1);
    assert!(matches!(
        Map::derive(&Table::parse(&over).unwrap()),
        Err(IndexError::TooManyStates)
    ));
    for states in 1..=16 {
        for classes in 1..=2 * states {
            let data = policy(states, classes);
            let table = Table::parse(&data).unwrap();
            let attempt = Map::derive(&table);
            if classes > 16 {
                assert!(matches!(attempt, Err(IndexError::TooManyClasses)));
            } else {
                let map = attempt.unwrap();
                assert_eq!(1 + *map.class.iter().max().unwrap(), classes);
                for s in 0..states {
                    for b in 0..=255 {
                        let k = b.min(classes - 1);
                        for e in [0, 1] {
                            let cell = map.step(s * 16 + e, b);
                            assert_eq!((cell / 16, cell % 16), ((k + s) % states, k / states));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn class_splits_that_appear_late() {
    // Each row splits a different byte. The final split produces class 17.
    let mut t = b"FT01".to_vec();
    t.push(15);
    for b in 1..=16 {
        t.extend([b - 1, 0, 0, b, 0, 1, 255, 0, 0]);
    }
    assert!(matches!(
        Map::derive(&Table::parse(&t).unwrap()),
        Err(IndexError::TooManyClasses)
    ));
    t.truncate(t.len() - 9);
    t.extend([255, 0, 0]);
    let table = Table::parse(&t).unwrap();
    let map = Map::derive(&table).unwrap();
    assert_eq!(map.class[0], map.class[255]);
    assert_ne!(map.class[0], map.class[15]);
    assert_eq!(map.step(14 << 4, 15), 1);
}

#[test]
fn all_packed_cell_bits_and_invalid_classes_are_checked() {
    let exact = policy(16, 16);
    let table = Table::parse(&exact).unwrap();
    let mut map = Map::derive(&table).unwrap();
    for i in 0..256 {
        for bit in 0..8 {
            map.cells[i] ^= 1 << bit;
            assert_eq!(map.validate(&table), Err(IndexError::Inconsistent));
            map.cells[i] ^= 1 << bit;
            map.class[i] ^= 1 << bit;
            assert_eq!(map.validate(&table), Err(IndexError::Inconsistent));
            map.class[i] ^= 1 << bit;
        }
    }
    assert_eq!(map.validate(&table), Ok(()));
}

fn pair() -> Checked<'static> {
    check(
        Abi::Windows,
        include_bytes!("../../../examples/fold/pair-windows.bin"),
        include_bytes!("../../../examples/fold/crlf.ft01"),
        include_bytes!("../../../examples/fold/pair-windows.sf01"),
    )
    .unwrap()
}
fn mask() -> Checked<'static> {
    check(
        Abi::SystemV,
        include_bytes!("../../../examples/fold/mask-sysv.bin"),
        include_bytes!("../../../examples/fold/crlf.ft01"),
        include_bytes!("../../../examples/fold/mask-sysv.sf01"),
    )
    .unwrap()
}

#[test]
fn scoped_progress_and_failure_atomicity() {
    let (first, second) = (pair(), mask());
    let mut s = Stream::new(&first).unwrap();
    s.check(&first, 0, b"\r", |_| Some(1 << 32)).unwrap();
    {
        let mut quick = s.indexed().unwrap();
        assert_eq!(
            quick.check(&second, 2, b"\n", |_| panic!()),
            Err(Failure::Position)
        );
        for (r, e) in [
            (None, Failure::Unavailable),
            (Some(0), Failure::Disagreement),
            (Some(2), Failure::ImpossibleCount),
            (Some(1 << 32), Failure::UnknownState),
            (Some(1 << 40), Failure::ReservedBits),
            (Some((255 << 32) | 1), Failure::Disagreement),
        ] {
            assert_eq!(quick.check(&second, 1, b"\n", |_| r), Err(e));
            assert_eq!((quick.offset(), quick.state(), quick.events()), (1, 1, 0));
        }
        quick
            .check(&second, 1, b"\n\r", |x| {
                assert_eq!(x.seed, 255);
                Some((255 << 32) | 1)
            })
            .unwrap();
        quick.check(&first, 3, b"", |_| Some(1 << 32)).unwrap();
    }
    s.check(&first, 3, b"\n", |_| Some(1)).unwrap();
    assert_eq!((s.offset(), s.events(), s.state()), (4, 2, 0));
}

#[test]
fn last_legal_event_and_bad_initial_state() {
    let c = pair();
    let mut s = Stream::new(&c).unwrap();
    s.reports.accepted = super::super::Progress {
        offset: u64::MAX - 1,
        events: u64::MAX - 1,
        state: 1,
    };
    let mut q = s.indexed().unwrap();
    q.check(&c, u64::MAX - 1, b"\n", |_| Some(1)).unwrap();
    q.check(&c, u64::MAX, b"", |_| Some(0)).unwrap();
    assert_eq!(
        q.check(&c, u64::MAX, b"a", |_| panic!()),
        Err(Failure::Length)
    );
    assert_eq!((q.offset(), q.events()), (u64::MAX, u64::MAX));
    let mut s = Stream::new(&c).unwrap();
    s.reports.accepted.state = 16;
    assert_eq!(
        s.indexed().unwrap().check(&c, 0, b"", |_| panic!()),
        Err(Failure::InvalidModel)
    );
}
