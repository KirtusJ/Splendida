//! Independent instruction and transfer controls. Only data are read.
use splendida::{
    fold::Abi,
    grouped::{check, transfer, MAX_IMAGE},
    packed::{self, derive, Error, Layout},
};
const UTF: &[u8] = include_bytes!("../examples/states/unicode.ft01");
const MAIL: &[u8] = include_bytes!("../examples/states/mail.ft01");
const BLOCK: &[u8] = include_bytes!("../examples/states/blocks.ft01");
const OLD: [(Abi, &str, &[u8]); 2] = [
    (
        Abi::SystemV,
        "sysv",
        include_bytes!("../examples/packed/p64-sysv.bin"),
    ),
    (
        Abi::Windows,
        "windows",
        include_bytes!("../examples/packed/p64-windows.bin"),
    ),
];

fn read(name: &str, k: u8) -> Vec<u8> {
    std::fs::read(format!("examples/grouped/{name}-{k}.bin")).unwrap()
}

#[test]
fn paired_receipts() {
    for (a, name, old) in OLD {
        for p in [UTF, MAIL, BLOCK] {
            let row = derive(Layout::P64, p).unwrap();
            let data = row.as_bytes();
            let prior = packed::check(Layout::P64, a, p, old, data).unwrap();
            for k in 2..=8u8 {
                let img = read(name, k);
                let full = check(a, k, p, &img, data).unwrap();
                let changed = transfer(prior, k, &img).unwrap();
                for c in [full, changed] {
                    assert_eq!(c.steps(), k);
                    assert_eq!(c.abi(), a);
                    assert!(std::ptr::eq(c.policy(), p));
                    assert!(std::ptr::eq(c.image(), img.as_slice()));
                    assert!(std::ptr::eq(c.data(), data));
                    for s in 0..=u8::MAX {
                        assert_eq!(c.accepts(s), prior.accepts(s));
                    }
                }
                for width in 0..=255 {
                    if width != k {
                        assert_eq!(transfer(prior, width, &img).unwrap_err(), Error::Code);
                    }
                }
                let other = read(if name == "sysv" { "windows" } else { "sysv" }, k);
                assert_eq!(transfer(prior, k, &other).unwrap_err(), Error::Code);
            }
        }
    }
    let v = derive(Layout::P32, UTF).unwrap();
    let old = packed::check(
        Layout::P32,
        Abi::Windows,
        UTF,
        include_bytes!("../examples/packed/p32-windows.bin"),
        v.as_bytes(),
    )
    .unwrap();
    assert_eq!(
        transfer(old, 4, &read("windows", 4)).unwrap_err(),
        Error::Layout
    );
}

#[test]
fn full_byte_mutations() {
    let table = derive(Layout::P64, UTF).unwrap();
    let data = table.as_bytes();
    let mut codes = 0;
    for (a, name, raw) in OLD {
        let old = packed::check(Layout::P64, a, UTF, raw, data).unwrap();
        for k in 2..=8 {
            let mut img = read(name, k);
            assert!(img.len() <= MAX_IMAGE);
            for j in 0..img.len() {
                assert_eq!(transfer(old, k, &img[..j]).unwrap_err(), Error::Code);
                let initial = img[j];
                for d in 1..=255 {
                    img[j] = initial ^ d;
                    assert_eq!(transfer(old, k, &img).unwrap_err(), Error::Code);
                    codes += 1;
                }
                img[j] = initial;
            }
            img.push(0);
            assert_eq!(transfer(old, k, &img).unwrap_err(), Error::Code);
        }
    }
    assert_eq!(codes, 2429 * 255);
}

#[test]
fn no_row_transfer_without_agreement() {
    let img = read("sysv", 4);
    let data = derive(Layout::P64, UTF).unwrap();
    let mut row = data.as_bytes().to_vec();
    for pos in 0..row.len() {
        for bit in 0..8 {
            row[pos] ^= 1 << bit;
            let error = check(Abi::SystemV, 4, UTF, &img, &row).unwrap_err();
            if (0x87 >> bit) & 1 == 1 {
                assert!(matches!(error, Error::Reserved { .. }));
            } else {
                assert!(matches!(error, Error::Mismatch { .. }));
            }
            row[pos] ^= 1 << bit;
        }
    }
    assert!(check(Abi::SystemV, 4, MAIL, &img, &row).is_err());
    assert!(check(Abi::SystemV, 4, UTF, &img, &row[1..]).is_err());
    assert!(check(Abi::SystemV, 4, &UTF[1..], &img, &row).is_err());
}
