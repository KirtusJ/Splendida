//! Application witnesses and adverse cases. Only data enter the checker.
use splendida::fold::{check, prove, Abi, Error, Table, Transition, MAX_CERTIFICATE, MAX_TABLE};
const CRLF: &[u8] = include_bytes!("../examples/fold/crlf.ft01");
const PAIR: &[u8] = include_bytes!("../examples/fold/pair-windows.bin");
const MAP: &[u8] = include_bytes!("../examples/fold/pair-windows.sf01");

#[test]
fn independent_crlf_table() {
    let t = Table::parse(CRLF).unwrap();
    assert_eq!(t.states(), 2);
    assert!(t.row(2).is_none());
    for s in 0..=1 {
        let row = t.row(s).unwrap();
        for b in 0..=255u8 {
            assert_eq!(
                row[usize::from(b)],
                Transition {
                    next: u8::from(b == 13),
                    event: s == 1 && b == 10
                }
            );
        }
    }
}

#[test]
fn two_encodings_both_conventions_and_a_well_typed_error() {
    let fixtures: [(Abi, &[u8], &[u8], u8); 4] = [
        (Abi::Windows, PAIR, MAP, 1),
        (
            Abi::SystemV,
            include_bytes!("../examples/fold/pair-sysv.bin"),
            include_bytes!("../examples/fold/pair-sysv.sf01"),
            1,
        ),
        (
            Abi::Windows,
            include_bytes!("../examples/fold/mask-windows.bin"),
            include_bytes!("../examples/fold/mask-windows.sf01"),
            255,
        ),
        (
            Abi::SystemV,
            include_bytes!("../examples/fold/mask-sysv.bin"),
            include_bytes!("../examples/fold/mask-sysv.sf01"),
            255,
        ),
    ];
    for (abi, b, m, one) in fixtures {
        let found = prove(abi, b, CRLF).unwrap();
        assert_eq!(found.as_bytes(), m);
        let c = check(abi, b, CRLF, m).unwrap();
        assert_eq!(c.abi(), abi);
        assert_eq!(c.image(), b);
        assert_eq!(c.table(), CRLF);
        assert_eq!(c.encode(0), Some(0));
        assert_eq!(c.encode(1), Some(one));
        assert_eq!(c.encode(2), None);
        assert_eq!(c.decode(one), Some(1));
        assert_eq!(c.decode(2), None);
        for (_, _, other, _) in fixtures {
            assert_eq!(check(abi, b, CRLF, other).is_ok(), m == other);
        }
    }
    for (abi, code, map) in [
        (
            Abi::Windows,
            include_bytes!("../examples/fold/lost-carry-windows.bin").as_slice(),
            MAP,
        ),
        (
            Abi::SystemV,
            include_bytes!("../examples/fold/lost-carry-sysv.bin").as_slice(),
            fixtures[1].2,
        ),
    ] {
        let mismatch = Error::Step {
            state: 1,
            byte: 13,
            expected: Transition {
                next: 1,
                event: false,
            },
            actual: Transition {
                next: 0,
                event: false,
            },
        };
        assert_eq!(prove(abi, code, CRLF).unwrap_err(), mismatch);
        assert_eq!(check(abi, code, CRLF, map).unwrap_err(), mismatch);
    }
}

#[test]
fn reject_incomplete_and_ambiguous_inputs() {
    for k in 0..CRLF.len() {
        assert!(Table::parse(&CRLF[..k]).is_err())
    }
    for k in 0..PAIR.len() {
        assert!(check(Abi::Windows, &PAIR[..k], CRLF, MAP).is_err())
    }
    for k in 0..MAP.len() {
        assert!(check(Abi::Windows, PAIR, CRLF, &MAP[..k]).is_err())
    }
    let mut partial = PAIR.to_vec();
    partial[19..22].copy_from_slice(&[0x45, 0x31, 0xdb]); // reads dead R11
    assert_eq!(
        check(Abi::Windows, &partial, CRLF, MAP).unwrap_err(),
        Error::Code
    );
    for b in 0..=255 {
        for (i, &old) in MAP.iter().enumerate() {
            let mut mutated = MAP.to_vec();
            mutated[i] = b;
            assert_eq!(check(Abi::Windows, PAIR, CRLF, &mutated).is_ok(), b == old);
        }
        assert!(check(Abi::Windows, PAIR, CRLF, &[MAP, &[b]].concat()).is_err());
        assert!(check(Abi::Windows, &[PAIR, &[b]].concat(), CRLF, MAP).is_err());
        assert!(check(Abi::Windows, PAIR, &[CRLF, &[b]].concat(), MAP).is_err());
    }
    for table in [
        b"FT01\x00\x00\x00\x00\xff\x00\x00".as_slice(), // redundant
        b"FT01\x00\x07\x00\x00\x07\x00\x01\xff\x00\x00", // repeated endpoint
        b"FT01\x00\xff\x01\x00",
        b"FT01\x00\xff\x00\x02",
        b"FT01\x00\xfe\x00\x00",
        b"FT01\xff\xff\x00\x00",
    ] {
        assert!(Table::parse(table).is_err())
    }
    // Different, canonical receiver policy that forbids the LF event.
    let spec = b"FT01\x01\x0c\0\0\r\x01\0\xff\0\0\x0c\0\0\r\x01\0\xff\0\0";
    assert!(matches!(
        check(Abi::Windows, PAIR, spec, MAP),
        Err(Error::Step {
            state: 1,
            byte: 10,
            ..
        })
    ));
}

fn image(body: &[u8]) -> Vec<u8> {
    let mut out = [&PAIR[..19], body, &PAIR[44..]].concat();
    let n = out.len();
    out[13] = 13 + body.len() as u8;
    out[n - 9] = 0u8.wrapping_sub(out[13]);
    out
}

#[test]
fn unreachable_states_need_supplied_evidence() {
    // State is unchanged. Emitted bit always 0.
    let code = image(&[0x45, 0x31, 0xc0, 0x44, 0x01, 0xc0]);
    let two = b"FT01\x01\xff\x00\x00\xff\x01\x00";
    assert_eq!(
        prove(Abi::Windows, &code, two).unwrap_err(),
        Error::Unreached(1)
    );
    check(Abi::Windows, &code, two, MAP).unwrap();
    let wrong = b"FT01\x01\xff\x00\x00\xff\x01\x01";
    assert!(matches!(
        check(Abi::Windows, &code, wrong, MAP),
        Err(Error::Step { state: 1, .. })
    ));
    let collapse = b"FT01\x01\xff\x01\x00\xff\x01\x00";
    assert!(matches!(
        prove(Abi::Windows, &code, collapse),
        Err(Error::Collision { .. })
    ));
    let bad_event = b"FT01\x01\xff\x01\x01\xff\x01\x00";
    assert!(matches!(
        prove(Abi::Windows, &code, bad_event),
        Err(Error::Event { .. })
    ));
}

#[test]
fn largest_table_and_last_representative() {
    // The next state equals the input, so every state is reachable.
    let code = image(&[0x45, 0x89, 0xc2, 0x45, 0x31, 0xc0, 0x44, 0x01, 0xc0]);
    let mut table = b"FT01\xff".to_vec();
    for _ in 0..256 {
        for i in 0..=255u8 {
            table.extend([i, i, 0]);
        }
    }
    assert_eq!(table.len(), MAX_TABLE);
    let m = prove(Abi::Windows, &code, &table).unwrap();
    assert_eq!(m.as_bytes().len(), MAX_CERTIFICATE);
    let ok = check(Abi::Windows, &code, &table, m.as_bytes()).unwrap();
    assert_eq!(ok.decode(255), Some(255));
    assert_eq!(ok.encode(255), Some(255));
    *table.last_mut().unwrap() = 1;
    assert!(matches!(
        check(Abi::Windows, &code, &table, m.as_bytes()),
        Err(Error::Step {
            state: 255,
            byte: 255,
            ..
        })
    ));
}
