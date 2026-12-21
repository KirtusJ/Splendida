//! Independent ER01 recognition and row evaluation. The primary engine
//! stores an instruction list. Here each block transforms 256 columns.
use super::{Abi, Error, Range, Registers, NO};

pub(in crate::fold) fn body(abi: Abi, image: &[u8]) -> Result<&[u8], Error> {
    let code = match abi {
        Abi::Windows => image.strip_prefix(b"\x49\x89\xc9\x45\x0f\xb6\xd0"),
        Abi::SystemV => image.strip_prefix(b"\x49\x89\xf9\x44\x0f\xb6\xd2\x89\xf2"),
    }
    .ok_or(NO)?;
    let rest = code
        .strip_prefix(b"\x31\xc0\x85\xd2\x0f\x84")
        .and_then(|s| s.strip_suffix(b"\x49\xc1\xe2\x20\x4c\x09\xd0\xc3"))
        .ok_or(NO)?;
    let (lo, middle) = rest.split_first_chunk::<4>().ok_or(NO)?;
    let (work, hi) = middle.split_last_chunk::<4>().ok_or(NO)?;
    // Relative to each branch's own end. Include the backward displacement.
    let span = i32::try_from(middle.len()).map_err(|_| NO)?;
    if i32::from_le_bytes(*lo) != span || i32::from_le_bytes(*hi) != -span {
        return Err(NO);
    }
    let code = work
        .strip_prefix(b"\x45\x0f\xb6\x01")
        .and_then(|s| s.strip_suffix(b"\x49\xff\xc1\xff\xca\x0f\x85"))
        .ok_or(NO)?;
    if !(6..=192).contains(&code.len()) {
        return Err(NO);
    }
    Ok(code)
}

fn literal(v: &mut &[u8], b: &[u8]) -> Result<(), Error> {
    *v = v.strip_prefix(b).ok_or(NO)?;
    Ok(())
}
fn take<const N: usize>(v: &mut &[u8]) -> Result<[u8; N], Error> {
    let (val, rest) = v.split_first_chunk::<N>().ok_or(NO)?;
    *v = rest;
    Ok(*val)
}

fn bank(code: &mut &[u8], r: &mut Registers) -> Result<(), Error> {
    literal(code, b"\x41\xbb\0\0\0\0")?;
    let mut prior = None;
    let mut rows = 0;
    let mut words = [0u64; 256];
    while code.starts_with(b"\x41\x80\xf8") {
        literal(code, b"\x41\x80\xf8")?;
        let [k] = take(code)?;
        if prior.is_some_and(|v| v >= k) || rows >= 8 {
            return Err(NO);
        }
        prior = Some(k);
        rows += 1;
        literal(code, b"\x48\xb9")?;
        let packed = u64::from_le_bytes(take(code)?);
        literal(code, b"\x4c\x0f\x43\xd9")?;
        for (w, x) in words.iter_mut().zip(r.v[0]) {
            if x >= k {
                *w = packed;
            }
        }
    }
    if rows == 0 {
        return Err(NO);
    }
    literal(
        code,
        b"\x44\x89\xc1\xc1\xe1\x02\x49\xd3\xeb\x41\x83\xe3\x0f",
    )?;
    r.v[3] = core::array::from_fn(|i| (words[i].wrapping_shr(u32::from(r.v[0][i]) * 4) & 15) as u8);
    r.range[3] = Range::Byte;
    Ok(())
}

fn matrix(code: &mut &[u8], r: &mut Registers) -> Result<(), Error> {
    literal(code, b"\x44\x89\xc1\x81\xe9")?;
    let base = u32::from_le_bytes(take(code)?);
    literal(code, b"\x81\xf9")?;
    let width = u32::from_le_bytes(take(code)?);
    literal(code, b"\x45\x19\xc0\x41\x81\xe0")?;
    let bits = u32::from_le_bytes(take(code)?);
    literal(code, b"\xc1\xe9")?;
    let [shift] = take(code)?;
    if shift > 6 || width != 4u32 << shift || base > 256 - width {
        return Err(NO);
    }
    literal(
        code,
        b"\xc1\xe1\x03\x41\xd3\xe8\x44\x89\xd1\x83\xe1\x07\x41\x0f\xa3\xc8\x41\x0f",
    )?;
    let [cc] = take(code)?;
    if cc != 0x92 && cc != 0x93 {
        return Err(NO);
    }
    literal(code, b"\xc0\x45\x0f\xb6\xc0")?;
    let [input, _, state, _] = &mut r.v;
    for (x, &s) in input.iter_mut().zip(state.iter()) {
        let diff = u32::from(*x).wrapping_sub(base);
        let gate = if diff < width { bits } else { 0 };
        let word = gate.wrapping_shr((diff >> shift).wrapping_mul(8));
        let carry = (word >> (s % 8)) & 1;
        *x = (carry as u8) ^ (cc - 0x92);
    }
    r.range[0] = Range::Bit;
    Ok(())
}

fn replace(code: &mut &[u8], r: &mut Registers) -> Result<(), Error> {
    literal(code, b"\x44\x89\xd1\xc1\xe1\x02\x41\xba")?;
    let packed = u32::from_le_bytes(take(code)?);
    literal(code, b"\x41\xd3\xea\x41\x83\xe2\x0f")?;
    r.v[2] = r.v[2].map(|s| (packed.wrapping_shr(4 * u32::from(s)) & 15) as u8);
    r.range[2] = Range::Byte;
    Ok(())
}

pub(super) fn extend(code: &mut &[u8], r: &mut Registers) -> Result<bool, Error> {
    match code {
        [0x41, 0xbb, ..] => bank(code, r)?,
        [0x44, 0x89, 0xc1, ..] => matrix(code, r)?,
        [0x44, 0x89, 0xd1, ..] => replace(code, r)?,
        _ => return Ok(false),
    }
    Ok(true)
}
