//! Independent dense state arithmetic and rollback checks for the sequential verifier.
use splendida::{
    events::{Audit, Error, Observation},
    fold::Table,
};

#[test]
fn partitions_and_mutations() {
    // A true transition toggles on an incoming one when the prior bit was zero.
    let p = Table::parse(b"FT01\x01\0\0\0\xff\x01\x01\0\0\0\xff\x01\0").unwrap();
    let mut rejections = 0;
    for bits in 0..=255u8 {
        let input: [u8; 8] = std::array::from_fn(|i| (bits >> i) & 1);
        for k in [0, 1, 2, 3, 4, 7, u64::MAX] {
            for cut in 0..=8 {
                let mut a = Audit::start(&p, k);
                assert_eq!(a.ordinal(), k);
                for (b, e) in [(0, cut), (cut, 8)] {
                    let hits: Vec<_> = (0..e)
                        .filter(|&i| input[i] != 0 && (i == 0 || input[i - 1] == 0))
                        .collect();
                    let v = Observation {
                        length: e as u64,
                        count: hits.len() as u64,
                        state: if e == 0 { 0 } else { input[e - 1] },
                        offset: hits
                            .iter()
                            .enumerate()
                            .find(|&(i, _)| i as u64 == k)
                            .map(|(_, v)| *v as u64),
                    };
                    let prev = a.accepted();
                    for bad in [
                        Observation {
                            length: v.length + 1,
                            ..v
                        },
                        Observation {
                            count: v.count + 1,
                            ..v
                        },
                        Observation {
                            state: v.state ^ 1,
                            ..v
                        },
                        Observation {
                            offset: Some(u64::MAX),
                            ..v
                        },
                        Observation {
                            offset: if v.offset.is_some() { None } else { Some(0) },
                            ..v
                        },
                    ] {
                        assert_eq!(
                            a.verify(&input[b..e], bad),
                            Err(Error::Mismatch { expected: v })
                        );
                        assert_eq!(a.accepted(), prev);
                        rejections += 1;
                    }
                    a.verify(&input[b..e], v).unwrap();
                    assert_eq!(a.accepted(), v);
                }
            }
        }
    }
    assert_eq!(rejections, 161280);
}

#[test]
fn valid_policy_substitution_can_pass_one_chunk_and_fail_later() {
    let stops = Table::parse(b"FT01\0\0\0\x01\xff\0\0").unwrap();
    let none = Table::parse(b"FT01\0\xff\0\0").unwrap();
    let mut wanted = Audit::start(&stops, 0);
    let mut wrong = Audit::start(&none, 0);
    let first = Observation {
        length: 2,
        ..Default::default()
    };
    wanted.verify(b"xy", first).unwrap();
    wrong.verify(b"xy", first).unwrap();
    let second = Observation {
        length: 3,
        count: 1,
        offset: Some(2),
        state: 0,
    };
    wanted.verify(&[0], second).unwrap();
    assert!(wrong.verify(&[0], second).is_err());
    assert_eq!(wrong.accepted(), first);
}
