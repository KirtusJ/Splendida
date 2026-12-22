use splendida::fold::{
    stream::{Failure, Reports, Stream},
    Abi, Error, Profile, Retained,
};
const POLICY: &[u8] = include_bytes!("../examples/fold/crlf.ft01");
const PAIR: &[u8] = include_bytes!("../examples/fold/pair-sysv.bin");
const CERT: &[u8] = include_bytes!("../examples/fold/pair-sysv.sf01");
const MASK: &[u8] = include_bytes!("../examples/fold/mask-sysv.bin");
const MASK_CERT: &[u8] = include_bytes!("../examples/fold/mask-sysv.sf01");

#[test]
fn isolated_call_has_no_state_import() {
    use splendida::fold::stream::replay_call;
    let keep = Retained::check(Profile::Ef01, Abi::SystemV, MASK, POLICY, MASK_CERT).unwrap();
    let view = keep.bind(Profile::Ef01, Abi::SystemV, MASK).unwrap();
    assert_eq!(
        replay_call(&view, 1, b"\n", |r| {
            assert_eq!(r.seed, 255);
            Some(1)
        }),
        Ok((1, 0))
    );
    assert_eq!(
        replay_call(&view, 1, b"\n", |_| Some(0)),
        Err(Failure::Disagreement)
    );
    assert_eq!(
        replay_call(&view, 255, b"", |_| panic!("invalid logical seed invoked")),
        Err(Failure::InvalidModel)
    );
    assert_eq!(
        replay_call(&view, 1, b"", |_| Some(255u64 << 32)),
        Ok((0, 1))
    );
    assert_eq!(Stream::from_retained(&keep).unwrap().state(), 0);
}

#[test]
fn equality_uses_full_length_profile_and_abi() {
    let mut image = PAIR.to_vec();
    let mut proof = CERT.to_vec();
    let keep = Retained::check(Profile::Ef01, Abi::SystemV, &image, POLICY, &proof).unwrap();
    image.fill(0);
    proof.fill(0);
    assert_eq!(keep.image(), PAIR);
    let copy = PAIR.to_vec();
    let view = keep.bind(Profile::Ef01, Abi::SystemV, &copy).unwrap();
    assert!(core::ptr::eq(view.image(), copy.as_slice()));
    assert_ne!(view.image().as_ptr(), keep.image().as_ptr());
    assert!(keep.bind(Profile::Er01, Abi::SystemV, PAIR).is_err());
    assert!(keep.bind(Profile::Ef01, Abi::Windows, PAIR).is_err());
    let mut longer = copy.clone();
    longer.push(0);
    for other in [&PAIR[1..], longer.as_slice(), &image, MASK, &[]] {
        assert_eq!(
            keep.bind(Profile::Ef01, Abi::SystemV, other).unwrap_err(),
            Error::Code
        );
    }
    for i in 0..copy.len() {
        for bit in 0..8 {
            let mut flipped = copy.clone();
            flipped[i] ^= 1 << bit;
            assert!(keep.bind(Profile::Ef01, Abi::SystemV, &flipped).is_err());
        }
    }
    assert!(Retained::check(Profile::Ef01, Abi::SystemV, PAIR, POLICY, MASK_CERT).is_err());
    assert!(matches!(
        Retained::check(
            Profile::Ef01,
            Abi::SystemV,
            include_bytes!("../examples/fold/lost-carry-sysv.bin"),
            POLICY,
            CERT
        ),
        Err(Error::Step { .. })
    ));
}

#[test]
fn mapping_retires_without_invalidating_cursor() {
    let (mut stream, mut report) = {
        let keep = Retained::check(Profile::Ef01, Abi::SystemV, PAIR, POLICY, CERT).unwrap();
        let view = keep.bind(Profile::Ef01, Abi::SystemV, PAIR).unwrap();
        let mut s = Stream::from_retained(&keep).unwrap();
        let r = Reports::from_retained(&keep);
        s.check(&view, 0, b"\r", |_| {
            Some(u64::from(view.encode(1).unwrap()) << 32)
        })
        .unwrap();
        (s, r)
    };
    let keep = Retained::check(Profile::Ef01, Abi::SystemV, MASK, POLICY, MASK_CERT).unwrap();
    let view = keep.bind(Profile::Ef01, Abi::SystemV, MASK).unwrap();
    // An in-range but wrong answer fails replay. The old prefix remains usable.
    assert_eq!(
        stream.check(&view, 1, b"\n", |_| Some(0)),
        Err(Failure::Disagreement)
    );
    assert_eq!(
        (stream.offset(), stream.state(), stream.events()),
        (1, 1, 0)
    );
    stream
        .check(&view, 1, b"\n", |req| {
            assert_eq!(req.seed, 255);
            Some(1)
        })
        .unwrap();
    assert_eq!(
        (stream.offset(), stream.state(), stream.events()),
        (2, 0, 1)
    );
    report.record(&view, 0, b"\r\n", |_| Some(0)).unwrap();
    assert_eq!(report.events(), 0); // Shape alone cannot prove this count.
}
