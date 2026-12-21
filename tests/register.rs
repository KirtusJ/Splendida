//! Standalone ER01 fixture. A rotating state with byte-dependent toggles.
//! All synthetic programs go only to the decoder, never to the processor.
use splendida::fold::{self, Abi::Windows, Error, Profile::Er01};

fn input(d: u8, invert: bool) -> (Vec<u8>, Vec<u8>) {
    let width = 4u32 << d;
    let base = 256 - width;
    let mask = 0x810442a5u32;
    let mut code = Vec::from(&b"\x41\xbb\0\0\0\0\x41\x80\xf8\x80\x48\xb9"[..]);
    code.extend_from_slice(&0x7654_3210_7654_3210u64.to_le_bytes());
    code.extend_from_slice(b"\x4c\x0f\x43\xd9\x44\x89\xc1\xc1\xe1\x02\x49\xd3\xeb\x41\x83\xe3\x0f");
    code.extend_from_slice(b"\x44\x89\xc1\x81\xe9");
    code.extend_from_slice(&base.to_le_bytes());
    code.extend_from_slice(b"\x81\xf9");
    code.extend_from_slice(&width.to_le_bytes());
    code.extend_from_slice(b"\x45\x19\xc0\x41\x81\xe0");
    code.extend_from_slice(&mask.to_le_bytes());
    code.extend_from_slice(&[0xc1, 0xe9, d]);
    code.extend_from_slice(
        b"\xc1\xe1\x03\x41\xd3\xe8\x44\x89\xd1\x83\xe1\x07\x41\x0f\xa3\xc8\x41\x0f",
    );
    code.push(0x92 + u8::from(invert));
    code.extend_from_slice(b"\xc0\x45\x0f\xb6\xc0\x44\x01\xc0\x44\x89\xd1\xc1\xe1\x02\x41\xba");
    code.extend_from_slice(&0x0765_4321u32.to_le_bytes());
    code.extend_from_slice(b"\x41\xd3\xea\x41\x83\xe2\x0f\x45\x31\xda");
    let dist = code.len() as i32 + 15;
    let mut image = Vec::from(&b"\x49\x89\xc9\x45\x0f\xb6\xd0\x31\xc0\x85\xd2\x0f\x84"[..]);
    image.extend_from_slice(&dist.to_le_bytes());
    image.extend_from_slice(b"\x45\x0f\xb6\x01");
    image.extend_from_slice(&code);
    image.extend_from_slice(b"\x49\xff\xc1\xff\xca\x0f\x85");
    image.extend_from_slice(&(-dist).to_le_bytes());
    image.extend_from_slice(b"\x49\xc1\xe2\x20\x4c\x09\xd0\xc3");

    let mut spec = b"FT01\x07".to_vec();
    for s in 0..8u8 {
        let mut row = Vec::<[u8; 3]>::new();
        for b in 0..=255u8 {
            let next = ((s + 1) % 8) ^ if b >= 128 { b % 8 } else { 0 };
            let hit = u32::from(b) >= base
                && (mask.to_le_bytes()[((u32::from(b) - base) / (1 << d)) as usize] & (1 << s))
                    != 0;
            let edge = [b, next, u8::from(hit != invert)];
            if let Some(last) = row.last_mut() {
                if edge[1..] == last[1..] {
                    last[0] = b;
                    continue;
                }
            }
            row.push(edge);
        }
        for r in row {
            spec.extend_from_slice(&r)
        }
    }
    (image, spec)
}

#[test]
fn every_scale_and_polarity() {
    for d in 0..=6 {
        for invert in [false, true] {
            let (image, spec) = input(d, invert);
            let cert = fold::prove_profile(Er01, Windows, &image, &spec).unwrap();
            let map = cert.as_bytes();
            assert_eq!(map, b"SF01\x02\x07\0\x01\x02\x03\x04\x05\x06\x07");
            let checked = fold::check_profile(Er01, Windows, &image, &spec, map).unwrap();
            assert_eq!(checked.profile(), Er01);
            assert_eq!(
                fold::check(Windows, &image, &spec, map).unwrap_err(),
                Error::Code
            );
            assert_eq!(
                fold::check_profile(Er01, fold::Abi::SystemV, &image, &spec, map).unwrap_err(),
                Error::Certificate
            );
            let mut other_tag = map.to_vec();
            other_tag[4] = 1;
            assert_eq!(
                fold::check_profile(Er01, fold::Abi::SystemV, &image, &spec, &other_tag)
                    .unwrap_err(),
                Error::Code
            );
            let (other, _) = input(d, !invert);
            assert!(matches!(
                fold::check_profile(Er01, Windows, &other, &spec, map),
                Err(Error::Step {
                    state: 0,
                    byte: 0,
                    ..
                })
            ));
        }
    }
}

#[test]
fn malformed_or_missing_instruction_is_no_evidence() {
    let (image, spec) = input(0, false);
    for cut in 0..image.len() {
        assert_eq!(
            fold::prove_profile(Er01, Windows, &image[..cut], &spec).unwrap_err(),
            Error::Code
        );
    }
    for index in [
        0,
        13,
        21,
        21 + 37 + 5,
        21 + 37 + 11,
        21 + 37 + 27,
        image.len() - 12,
        image.len() - 1,
    ] {
        let mut changed = image.clone();
        changed[index] ^= 1;
        assert_eq!(
            fold::prove_profile(Er01, Windows, &changed, &spec).unwrap_err(),
            Error::Code,
            "{index}"
        );
    }
}
