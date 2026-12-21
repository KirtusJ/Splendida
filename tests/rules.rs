use splendida::sp01::{alternatives, prove, review, Failure};
use std::collections::BTreeSet;

#[test]
fn inverse_search_is_unique_and_bound_to_the_limit() {
    for (k, count) in [
        (0, 6),
        (10, 6),
        (126, 6),
        (127, 4),
        (128, 3),
        (0x7fff_ffff, 3),
        (0xffff_ff7f, 5),
        (0xffff_ff80, 6),
        (u32::MAX - 1, 6),
        (u32::MAX, 2),
    ] {
        let mut found = BTreeSet::new();
        alternatives(k, |rule, code| {
            assert!(found.insert(code.to_vec()));
            let checked = prove(k, code).unwrap();
            assert_eq!(checked.source(), code);
            assert_eq!(checked.limit(), k);
            assert_eq!(checked.rule(), rule);
            for other in [k ^ 1, k ^ 0x8000_0000] {
                assert_eq!(
                    prove(other, code).unwrap_err(),
                    Failure::Mismatch {
                        x: k.min(other) + 1,
                        actual: k > other,
                        expected: other > k
                    }
                );
            }
            for i in 0..code.len() {
                assert_eq!(prove(k, &code[..i]).unwrap_err(), Failure::Outside);
            }
        });
        assert_eq!(found.len(), count);
    }
}

#[test]
fn short_immediates_and_total_packet_binding() {
    for b in 0..=255u8 {
        let n = if b < 128 {
            b as u32
        } else {
            0xffff_ff00 + b as u32
        };
        let body = [0x31, 0xc0, 0x83, 0xff, b, 0x0f, 0x96, 0xc0, 0xc3];
        assert!(prove(n, &body).is_ok());
        if b >= 128 {
            assert!(matches!(
                prove(b as u32, &body),
                Err(Failure::Mismatch { .. })
            ));
        }
    }
    let original = *include_bytes!("../examples/ten.sp01");
    for i in 0..original.len() {
        for b in 0..=255 {
            let mut trial = original;
            trial[i] = b;
            if b != original[i] {
                assert!(review(&trial).is_err());
            }
        }
    }
}

#[test]
fn partial_consumer_controls() {
    let signed = [0x31, 0xc0, 0x83, 0xff, 10, 0x0f, 0x9e, 0xc0, 0xc3];
    assert_eq!(prove(10, &signed).unwrap_err(), Failure::Outside);
    let wrapped = [0x31, 0xc0, 0x83, 0xff, 0, 0x0f, 0x92, 0xc0, 0xc3];
    assert_eq!(
        prove(u32::MAX, &wrapped).unwrap_err(),
        Failure::Mismatch {
            x: 0,
            actual: false,
            expected: true
        }
    );
    let other_abi = [0x31, 0xc0, 0x83, 0xf9, 11, 0x0f, 0x92, 0xc0, 0xc3];
    assert_eq!(prove(10, &other_abi).unwrap_err(), Failure::Outside);
}
