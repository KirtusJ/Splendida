//! All request bodies in this file are data. The callback never invokes x86.
use splendida::fold::{
    self,
    stream::{Failure, Reports, Request, Stream},
    Abi, Checked, Table, Transition,
};

const CRLF: &[u8] = include_bytes!("../examples/fold/crlf.ft01");
const DIRECT: &[u8] = include_bytes!("../examples/fold/pair-windows.bin");
const MASK: &[u8] = include_bytes!("../examples/fold/mask-sysv.bin");
const MAP: &[u8] = b"SF01\x02\x01\x00\x01";

fn pair() -> Checked<'static> {
    fold::check(Abi::Windows, DIRECT, CRLF, MAP).unwrap()
}
fn mask(t: &[u8]) -> Checked<'_> {
    fold::check(Abi::SystemV, MASK, t, b"SF01\x01\x01\x00\xff").unwrap()
}

fn simulate(call: Request<'_>) -> Option<u64> {
    let m = match (call.abi, call.image) {
        (Abi::SystemV, MASK) => 255,
        (Abi::Windows, DIRECT) => 1,
        _ => return None,
    };
    assert!(call.seed == 0 || call.seed == m);
    let mut cr = call.seed == m;
    let mut n = 0u64;
    for &b in call.input {
        n += u64::from(cr && b == 10);
        cr = b == 13;
    }
    Some(n | ((u64::from(cr) * u64::from(m)) << 32))
}

#[test]
fn switches_and_empty_chunks() {
    let fresh = CRLF.to_vec();
    let all = [pair(), mask(&fresh)];
    let mut buf = [0; 7];
    for len in 0..=buf.len() {
        for mut k in 0..3usize.pow(len as u32) {
            for b in &mut buf[..len] {
                *b = b"\r\nA"[k % 3];
                k /= 3;
            }
            let input = &buf[..len];
            let expected = input.windows(2).filter(|p| *p == b"\r\n").count() as u64;
            for split in 0..=len {
                for order in 0..2 {
                    let (a, b) = (&all[order], &all[1 - order]);
                    let mut strict = Stream::new(a).unwrap();
                    let mut log = Reports::new(a);
                    for (code, at, part) in [
                        (a, 0, &input[..split]),
                        (b, split, &[][..]),
                        (b, split, &input[split..]),
                    ] {
                        strict.check(code, at as u64, part, simulate).unwrap();
                        log.record(code, at as u64, part, simulate).unwrap();
                    }
                    let target = (len as u64, expected, u8::from(input.last() == Some(&13)));
                    assert_eq!((strict.offset(), strict.events(), strict.state()), target);
                    assert_eq!((log.offset(), log.events(), log.state()), target);
                    assert_eq!(strict.table(), CRLF);
                    assert_eq!(log.table(), CRLF);
                }
            }
        }
    }
}

#[test]
fn failures_are_atomic_and_forged_answers_stay_distinct() {
    let from = pair();
    let to = mask(CRLF);
    let mut scan = Stream::new(&from).unwrap();
    scan.check(&from, 0, b"\r\n\r", simulate).unwrap();
    let declined = |_: Request<'_>| -> Option<u64> { panic!("must refuse before callback") };
    for at in [0, 2, 4, u64::MAX] {
        assert_eq!(scan.check(&to, at, b"\n", declined), Err(Failure::Position));
    }
    let mut alt = DIRECT.to_vec();
    alt[25] = 11;
    let mut t = CRLF.to_vec();
    t[14] = 10;
    t[17] = 11;
    let other = fold::check(Abi::Windows, &alt, &t, MAP).unwrap();
    assert_eq!(
        scan.check(&other, 3, b"\n", declined),
        Err(Failure::DifferentTable)
    );
    for (word, err) in [
        (None, Failure::Unavailable),
        (Some(1 << 40), Failure::ReservedBits),
        (Some(u64::MAX), Failure::ReservedBits),
        (Some((1 << 32) | 1), Failure::UnknownState),
        (Some(2), Failure::ImpossibleCount),
        (Some(0), Failure::Disagreement),
        (Some((255 << 32) | 1), Failure::Disagreement),
    ] {
        assert_eq!(
            scan.check(&to, 3, b"\n", |req| {
                assert_eq!(req.seed, 255);
                word
            }),
            Err(err)
        );
        assert_eq!((scan.offset(), scan.events(), scan.state()), (3, 1, 1));
    }
    scan.check(&to, 3, b"\n", simulate).unwrap();
    assert_eq!((scan.offset(), scan.events(), scan.state()), (4, 2, 0));
    let mut low = Reports::new(&from);
    low.record(&from, 0, b"\r\n", |_| Some(0)).unwrap(); // A deliberate lie.
    assert_eq!(low.events(), 0);
    assert_eq!(
        low.record(&from, 2, b"", |_| Some(1 << 32)),
        Err(Failure::Disagreement)
    );
    // A wrong source buffer with the *expected offset* is outside both APIs.
    scan.check(&to, 4, b"\r\n", simulate).unwrap();
    assert_eq!((scan.offset(), scan.events()), (6, 3));
}

#[test]
fn counting_the_same_events_does_not_admit_a_continuation() {
    // The same NUL tally. A always returns raw state one on nonempty
    // input. B always returns zero. Neither carry affects the next event.
    let a = include_bytes!("../examples/observation/zeros.bin");
    let count = include_bytes!("../examples/observation/zeros.ft01");
    let two = b"FT01\x01\0\x01\x01\xff\x01\0\0\x01\x01\xff\x01\0";
    let source = fold::check(Abi::Windows, a, two, MAP).unwrap();
    let mut b = *a;
    assert_eq!(&b[33..37], &[0x41, 0x80, 0xca, 1]);
    b[36] = 0;
    let target = fold::check(Abi::Windows, &b, count, b"SF01\x02\0\0").unwrap();
    let evidence = fold::observe::compare(Abi::Windows, a, count).unwrap();
    assert_eq!(
        fold::observe::check(Abi::Windows, a, count, evidence.as_bytes())
            .unwrap()
            .finding(),
        fold::observe::Finding::EqualCounts
    );
    let mut scan = Stream::new(&source).unwrap();
    scan.check(&source, 0, b"\0", |_| Some((1 << 32) | 1))
        .unwrap();
    assert_eq!(
        scan.check(&target, 1, b"x", |_| panic!()),
        Err(Failure::DifferentTable)
    );
    assert_eq!(scan.state(), 1);
}

#[test]
fn direct_step_matches_expansion_at_all_boundaries() {
    // Largest canonical table. Every byte is its own maximal run.
    let mut data = b"FT01\xff".to_vec();
    for state in 0..=255u8 {
        for byte in 0..=255u8 {
            data.extend_from_slice(&[byte, state ^ byte, byte & 1]);
        }
    }
    let t = Table::parse(&data).unwrap();
    for state in 0..=255u8 {
        let row = t.row(state).unwrap();
        for b in 0..=255u8 {
            let want = Transition {
                next: state ^ b,
                event: b & 1 != 0,
            };
            assert_eq!(t.step(state, b), Some(want));
            assert_eq!(row[usize::from(b)], want);
        }
    }
    assert_eq!(Table::parse(CRLF).unwrap().step(2, 0), None);
}
