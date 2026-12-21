//! Byte, contract and observation checks without a native loader.
use splendida::fold::{
    self,
    scatter::{transfer, Error, Observed},
    seams::Cuts,
    Abi,
};

const POLICY: &[u8] = include_bytes!("../examples/scatter/gzip.ft01");
const CODE: &[u8] = include_bytes!("../examples/scatter/gzip-sysv.ef01");
const PROOF: &[u8] = include_bytes!("../examples/scatter/gzip-sysv.sf01");
const WRITE: &[u8] = include_bytes!("../examples/scatter/gzip-sysv.ew01");
fn base() -> fold::Checked<'static> {
    fold::check(Abi::SystemV, CODE, POLICY, PROOF).unwrap()
}

#[test]
fn admission_is_bound_to_the_exact_source() {
    assert_eq!(transfer(base(), WRITE).unwrap().image(), WRITE);
    assert!(fold::check(Abi::Windows, CODE, POLICY, PROOF).is_err());
    for n in 0..WRITE.len() {
        assert!(transfer(base(), &WRITE[..n]).is_err())
    }
    let mut v = WRITE.to_vec();
    for i in 0..WRITE.len() {
        for bit in 0..8 {
            v[i] ^= 1 << bit;
            assert!(transfer(base(), &v).is_err());
            v[i] ^= 1 << bit;
        }
    }
    v.push(0);
    assert!(transfer(base(), &v).is_err());
}

#[test]
fn events_at_cuts_and_complete_observations() {
    let p = transfer(base(), WRITE).unwrap();
    let input = b"\x1f\x8b\x1f\x1f\x8b\x1f";
    let before = [9, 9, 9];
    let out = [1, 4, 9];
    let want = (1u64 << 32) | 2;
    let written = Observed::Written { next: 1, count: 2 };
    assert_eq!(p.observe(0, input, &before, &out, want), Ok(written));
    for i in 0..out.len() {
        let mut bad = out;
        bad[i] ^= 1;
        assert_eq!(
            p.observe(0, input, &before, &bad, want),
            Err(Error::Slot(i))
        );
    }
    for i in 0..64 {
        assert_eq!(
            p.observe(0, input, &before, &out, want ^ (1u64 << i)),
            Err(Error::Result)
        )
    }
    assert_eq!(
        p.observe(0, input, &[9], &[9], (1u64 << 63) | 2),
        Ok(Observed::Short { needed: 2 })
    );
    assert_eq!(
        p.observe(0, input, &[9], &[1], (1u64 << 63) | 2),
        Err(Error::Slot(0))
    );
    assert_eq!(p.observe(0, input, &[], &[], want), Err(Error::Result));
    assert_eq!(
        p.observe(1, b"", &[], &[], 1u64 << 32),
        Ok(Observed::Written { next: 1, count: 0 })
    );
    assert_eq!(p.observe(2, b"", &[], &[], 0), Err(Error::State));
    let cut = Cuts::derive(p.source().table(), 0).unwrap();
    let s = cut.after(&input[..1]);
    assert_eq!(
        p.observe(s, &input[1..], &before, &[0, 3, 9], want),
        Ok(written)
    );
    assert!(p
        .observe(0, &input[1..], &before, &[0, 3, 9], want)
        .is_err());
}
