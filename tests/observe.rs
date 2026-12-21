//! Observable equality and disproof on inert inputs. Neither kind
//! of evidence authorizes a change to a saved state representation.
use splendida::fold::{
    self,
    observe::{check, compare, Error, Finding, MAX_EVIDENCE, MAX_WORD},
    Abi,
};

const A: Abi = Abi::Windows;
const NUL: &[u8] = include_bytes!("../examples/observation/zeros.bin");
const COUNT: &[u8] = include_bytes!("../examples/observation/zeros.ft01");
const DUP: &[u8] = include_bytes!("../examples/observation/zeros.sc01");
const EPOCH: &[u8] = include_bytes!("../examples/observation/epoch.bin");
const EVERY: &[u8] = include_bytes!("../examples/observation/epoch.ft01");
const SHIFT: &[u8] = include_bytes!("../examples/observation/nearby.ft01");
const ALL: &[u8] = include_bytes!("../examples/observation/epoch.sc01");
const WORD: &[u8] = include_bytes!("../examples/observation/nearby.sd01");
const PAIR: &[u8] = include_bytes!("../examples/fold/crlf.ft01");
const LOST: &[u8] = include_bytes!("../examples/fold/lost-carry-sysv.bin");

#[test]
fn same_counts_no_map() {
    let proof = compare(A, NUL, COUNT).unwrap();
    assert_eq!(proof.as_bytes(), DUP);
    let c = check(A, NUL, COUNT, DUP).unwrap();
    assert_eq!(c.image(), NUL);
    assert_eq!(c.table(), COUNT);
    assert_eq!(c.evidence(), DUP);
    assert_eq!(c.abi(), A);
    assert_eq!(c.word(), None);
    assert_eq!(c.finding(), Finding::EqualCounts);
    // The only possible strict map on this table would be 0 -> 0.
    assert!(matches!(
        fold::check(A, NUL, COUNT, b"SF01\x02\0\0"),
        Err(fold::Error::Step { .. })
    ));
    assert!(fold::prove(A, NUL, COUNT).is_err());
    assert!(fold::check(A, NUL, COUNT, DUP).is_err());
    assert!(check(A, NUL, COUNT, b"SF01\x02\0\0").is_err());
}

#[test]
fn least_event_difference_is_delayed() {
    let p = compare(Abi::SystemV, LOST, PAIR).unwrap();
    let d = check(Abi::SystemV, LOST, PAIR, p.as_bytes()).unwrap();
    assert_eq!(
        d.finding(),
        Finding::Different {
            receiver_event: true,
            program_event: false
        }
    );
    assert_eq!(d.word(), Some(&b"\r\r\n"[..]));
    let mut padded = p.as_bytes().to_vec();
    padded.push(0);
    assert_eq!(
        check(Abi::SystemV, LOST, PAIR, &padded).unwrap_err(),
        Error::NotFirstDifference
    );
    let long = b"SD01\x01xxx\r\r\n";
    assert_eq!(
        check(Abi::SystemV, LOST, PAIR, long).unwrap().word(),
        Some(&long[5..])
    );
    assert!(check(Abi::SystemV, LOST, PAIR, b"SD01\x01\r\n").is_err());
}

#[test]
fn fills_both_limits() {
    assert_eq!(MAX_EVIDENCE, ALL.len());
    assert_eq!(compare(A, EPOCH, EVERY).unwrap().as_bytes(), ALL);
    assert_eq!(
        check(A, EPOCH, EVERY, ALL).unwrap().finding(),
        Finding::EqualCounts
    );
    assert_eq!(WORD.len(), 5 + MAX_WORD);
    let p = compare(A, EPOCH, SHIFT).unwrap();
    assert_eq!(p.as_bytes(), WORD);
    let d = check(A, EPOCH, SHIFT, WORD).unwrap();
    assert_eq!(d.word(), Some(&[0u8; MAX_WORD][..]));
    assert_eq!(
        d.finding(),
        Finding::Different {
            receiver_event: true,
            program_event: false
        }
    );
    assert!(check(A, EPOCH, SHIFT, &WORD[..WORD.len() - 1]).is_err());
    let mut changed = WORD.to_vec();
    changed[5..].fill(255);
    assert_eq!(
        check(A, EPOCH, SHIFT, &changed).unwrap().finding(),
        d.finding()
    );
    changed.push(0);
    assert_eq!(check(A, EPOCH, SHIFT, &changed).unwrap_err(), Error::Format);
    assert_eq!(check(A, EPOCH, SHIFT, ALL).unwrap_err(), Error::NotClosed);
    assert!(check(A, EPOCH, EVERY, WORD).is_err());
}

#[test]
fn adversarial_shapes_and_policy_substitution() {
    for (image, table, evidence) in [(EPOCH, EVERY, ALL), (NUL, COUNT, DUP), (EPOCH, SHIFT, WORD)] {
        for i in 0..evidence.len() {
            // Do not execute 511 replays of almost the same negative path.
            if evidence == WORD && i > 8 {
                continue;
            }
            assert!(check(A, image, table, &evidence[..i]).is_err());
        }
        assert!(check(Abi::SystemV, image, table, evidence).is_err());
        let mut proof = evidence.to_vec();
        proof[4] = 1;
        assert!(check(A, image, table, &proof).is_err());
        proof[4] = 2;
        proof.push(0);
        assert!(check(A, image, table, &proof).is_err());
        for n in 0..image.len() {
            assert!(check(A, &image[..n], table, evidence).is_err());
            assert!(compare(A, &image[..n], table).is_err());
        }
    }
    let mut stale = COUNT.to_vec();
    stale[7] = 0;
    assert!(check(A, NUL, &stale, DUP).is_err()); // adjacent identical runs
    stale[10] = 1;
    assert_eq!(check(A, NUL, &stale, DUP).unwrap_err(), Error::NotClosed);
    let mut wrong = NUL.to_vec();
    let j = wrong
        .windows(4)
        .position(|w| w == [0x41, 0x80, 0xf8, 0])
        .unwrap();
    wrong[j + 3] = 1;
    assert_eq!(check(A, &wrong, COUNT, DUP).unwrap_err(), Error::NotClosed);
    for i in 0..DUP.len() {
        for x in 0..=255u8 {
            if x == DUP[i] {
                continue;
            }
            let mut d = DUP.to_vec();
            d[i] = x;
            assert!(check(A, NUL, COUNT, &d).is_err(), "{i} {x}");
        }
    }
}

#[test]
fn collapse_duplicate_receiver_states() {
    // Abstract 0 alternates to 1 then back on every byte. The output is
    // always zero. An inactive third row always emitting 1 is allowed.
    let t = b"FT01\x02\xff\x01\0\xff\0\0\xff\x02\x01";
    let mut image = NUL.to_vec();
    let i = image
        .windows(4)
        .position(|w| w == [0x41, 0x80, 0xf8, 0])
        .unwrap();
    // setb after unsigned comparison with zero is always false.
    image[i + 6] = 0x92;
    let p = compare(A, &image, t).unwrap();
    assert_eq!(p.finding(), Finding::EqualCounts);
    assert!(fold::prove(A, &image, t).is_err());
    assert!(check(A, &image, t, b"SC01\x02\x00\x01\0\0\0\0\x01\0").is_err());
    // Duplicate class numbers must use the least left state.
    let invalid = b"SC01\x02\x01\x01\0\0\x01\x01\0\0\x01\x01";
    assert!(check(A, &image, t, invalid).is_err());
}
