use splendida::{
    fold::Abi,
    packed::{check, derive, Error, Layout},
};
use Abi::*;
use Layout::*;
const L: [(Layout, Abi, &[u8]); 4] = [
    (
        P32,
        SystemV,
        include_bytes!("../examples/packed/p32-sysv.bin"),
    ),
    (
        P32,
        Windows,
        include_bytes!("../examples/packed/p32-windows.bin"),
    ),
    (
        P64,
        SystemV,
        include_bytes!("../examples/packed/p64-sysv.bin"),
    ),
    (
        P64,
        Windows,
        include_bytes!("../examples/packed/p64-windows.bin"),
    ),
];
const BLOCKS: &[u8] = include_bytes!("../examples/states/blocks.ft01");
const MAIL: &[u8] = include_bytes!("../examples/states/mail.ft01");
const UTF: &[u8] = include_bytes!("../examples/states/unicode.ft01");

#[test]
fn programs_are_specific_to_the_receiver() {
    for (mode, abi, image) in L {
        for raw in [BLOCKS, MAIL, UTF] {
            let data = derive(mode, raw).unwrap();
            let bytes = data.as_bytes();
            let c = check(mode, abi, raw, image, bytes).unwrap();
            assert_eq!(c.policy(), raw);
            assert_eq!(c.image(), image);
            assert_eq!(c.data(), bytes);
            assert_eq!(c.layout(), mode);
            assert_eq!(c.abi(), abi);
            for seed in 0..=255 {
                assert_eq!(c.accepts(seed), seed <= raw[4]);
            }
            for alt in [BLOCKS, MAIL, UTF] {
                if alt != raw {
                    assert!(check(mode, abi, alt, image, bytes).is_err());
                }
            }
            for (m2, a2, other) in L {
                if (m2, a2) != (mode, abi) {
                    assert_eq!(
                        check(mode, abi, raw, other, bytes).unwrap_err(),
                        Error::Code
                    );
                }
            }
            assert_eq!(
                check(mode, abi, raw, image, &bytes[1..]).unwrap_err(),
                Error::Layout
            );
            let mut copied = bytes.to_vec();
            copied.push(0);
            assert_eq!(
                check(mode, abi, raw, image, &copied).unwrap_err(),
                Error::Layout
            );
            let edge = bytes.len() - 1;
            copied.pop();
            copied[edge] ^= 64;
            match check(mode, abi, raw, image, &copied) {
                Err(Error::Unused {
                    byte: 255,
                    state: 7,
                }) if raw != UTF => {}
                Err(Error::Mismatch {
                    byte: 255,
                    state: 7,
                    ..
                }) if raw == UTF => {}
                r => panic!("{r:?}"),
            }
        }
    }
}

#[test]
fn diagnostic_boundary() {
    let (m, a, c) = L[2];
    let mut data = derive(m, UTF).unwrap().as_bytes().to_vec();
    data[147] ^= 1;
    assert_eq!(
        check(m, a, UTF, c, &data).unwrap_err(),
        Error::Reserved { byte: 18, state: 3 }
    );
    assert_eq!(check(m, a, b"", c, &data).unwrap_err(), Error::Policy);
    assert_eq!(check(m, a, b"", &[], &data).unwrap_err(), Error::Code);
    let late = include_bytes!("../examples/states/late.ft01");
    assert_eq!(derive(m, late).unwrap_err(), Error::TooManyStates);
    assert_eq!(
        check(m, a, late, c, &data).unwrap_err(),
        Error::TooManyStates
    );
}

#[test]
fn most_fragmented_runs() {
    let mut ft = b"FT01\x07".to_vec();
    for q in 0..8 {
        for b in 0..=255u8 {
            ft.extend([b, (b ^ q) & 7, b >> 7]);
        }
    }
    assert_eq!(ft.len(), splendida::packed::MAX_POLICY);
    for (m, a, c) in L {
        let proposal = derive(m, &ft).unwrap();
        let obj = check(m, a, &ft, c, proposal.as_bytes()).unwrap();
        for b in 0..256 {
            for q in 0..8 {
                let want = (((b ^ q) & 7) + ((b / 128) * 8)) as u8;
                let got = match m {
                    P32 => (obj.data()[4 * b + q / 2] >> (4 * (q % 2))) & 15,
                    P64 => obj.data()[8 * b + q] >> 3,
                };
                assert_eq!(got, want);
            }
        }
        // Change only the policy's first successor. The new policy remains canonical.
        ft[6] ^= 2;
        assert!(matches!(
            check(m, a, &ft, c, proposal.as_bytes()),
            Err(Error::Mismatch {
                state: 0,
                byte: 0,
                ..
            })
        ));
        ft[6] ^= 2;
    }
}

#[test]
fn single_bit_edits_do_not_preserve_the_claim() {
    let exhaustive = !cfg!(debug_assertions);
    let mut tries = 0;
    for (m, a, c) in [L[0], L[3]] {
        let mut data = derive(m, MAIL).unwrap().as_bytes().to_vec();
        for i in (0..data.len()).step_by(if exhaustive { 1 } else { 37 }) {
            for b in 0..8 {
                data[i] ^= 1 << b;
                assert!(check(m, a, MAIL, c, &data).is_err(), "stale bit {i}/{b}");
                data[i] ^= 1 << b;
                tries += 1
            }
        }
    }
    if exhaustive {
        assert_eq!(tries, 24_576);
    }
}
