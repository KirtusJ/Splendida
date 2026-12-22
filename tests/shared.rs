#![cfg(feature = "shared")]
#![forbid(unsafe_code)]
use splendida::fold::{
    stream::{ChangeError, Failure, Journal, SharedData},
    Abi, Profile, SharedCode,
};
use std::sync::Arc;

// All native words below are simulated. This test never executes a fixture.
const IMAGE: &[u8] = include_bytes!("../examples/fold/pair-windows.bin");
const MAP: &[u8] = include_bytes!("../examples/fold/pair-windows.sf01");
const PAIR: &[u8] = include_bytes!("../examples/fold/crlf.ft01");

fn code(table: Arc<[u8]>) -> SharedCode {
    SharedCode::check(Profile::Ef01, Abi::Windows, IMAGE, table, MAP).unwrap()
}

fn dense() -> Arc<[u16]> {
    (0..512)
        .map(|i| u16::from(i % 256 == 13) * 256 + u16::from(i == 266))
        .collect()
}

fn pair(seed: u8, input: &[u8]) -> u64 {
    let mut pending = seed == 1;
    let mut events = 0;
    for &b in input {
        events += u64::from(pending && b == b'\n');
        pending = b == b'\r';
    }
    (u64::from(pending) << 32) | events
}

#[test]
fn transfer_both_ways_releases_policy_and_retains_the_last_byte() {
    let table = Arc::from(PAIR);
    let allocation = Arc::downgrade(&table);
    let first = code(table);
    let mut j = Journal::from_code(&first);
    let r = first.view();
    let view = r.bind(Profile::Ef01, Abi::Windows, IMAGE).unwrap();
    j.check(&view, 0, b"\r\n\r", |req| Some(pair(req.seed, req.input)))
        .unwrap();
    drop(first);
    assert!(allocation.upgrade().is_some());
    let table = Arc::from(PAIR);
    let new = Arc::downgrade(&table);
    let data = SharedData::check(table, dense()).unwrap();
    j = j.retarget_data(&data).unwrap();
    assert!(allocation.upgrade().is_none());
    j.check_data(&data, 3, b"\n\r").unwrap();
    assert_eq!((j.offset(), j.events(), j.state()), (5, 2, 1));
    let third = code(Arc::from(PAIR));
    j = j.retarget_code(&third).unwrap();
    drop(data);
    assert!(new.upgrade().is_none());
    let r = third.view();
    let v = r.bind(Profile::Ef01, Abi::Windows, IMAGE).unwrap();
    j.check(&v, 5, b"\n", |req| Some(pair(req.seed, req.input)))
        .unwrap();
    assert_eq!((j.offset(), j.events(), j.state()), (6, 3, 0));
}

#[test]
fn failing_readbacks_do_not_contaminate_observations() {
    let a = code(Arc::from(PAIR));
    let r = a.view();
    let v = r.bind(Profile::Ef01, Abi::Windows, IMAGE).unwrap();
    let b = SharedData::check(Arc::from(PAIR), dense()).unwrap();
    let idle = SharedData::check(Arc::from(&b"FT01\0\xff\0\0"[..]), Arc::from([0; 256])).unwrap();
    let mut j = Journal::from_data(&b);
    j.check_data(&b, 0, b"\r").unwrap();
    assert_eq!(j.check_data(&idle, 1, b"\n"), Err(Failure::DifferentTable));
    assert_eq!(j.check(&v, 2, b"\n", |_| panic!()), Err(Failure::Position));
    assert_eq!(j.check(&v, 1, b"\n", |_| None), Err(Failure::Unavailable));
    assert_eq!(
        j.check(&v, 1, b"\n", |_| Some(0)),
        Err(Failure::Disagreement)
    );
    assert_eq!((j.offset(), j.events(), j.state()), (1, 0, 1));
    assert!(j.retarget_data(&idle).is_ok());
    j.check_data(&b, 1, b"\n").unwrap();
    assert!(matches!(
        j.retarget_data(&idle),
        Err(ChangeError::Event { .. })
    ));
    assert_eq!((j.offset(), j.events(), j.state()), (2, 1, 0));
}

#[test]
fn caller_cannot_change_bound_storage_with_copy_on_write() {
    let mut source: Arc<[u8]> = Arc::from(PAIR);
    let mut cells = dense();
    let mut img = IMAGE.to_vec();
    let c = SharedCode::check(Profile::Ef01, Abi::Windows, &img, source.clone(), MAP).unwrap();
    let data = SharedData::check(source.clone(), cells.clone()).unwrap();
    img[0] ^= 1;
    Arc::make_mut(&mut source)[0] ^= 1;
    Arc::make_mut(&mut cells)[266] = 0;
    assert_eq!(c.view().image(), IMAGE);
    assert_eq!(c.view().table(), PAIR);
    assert_eq!(data.view().table(), PAIR);
    assert!(c.view().bind(Profile::Ef01, Abi::Windows, &img).is_err());
    assert!(SharedData::check(source, dense()).is_err());
    assert!(SharedData::check(Arc::from(PAIR), cells).is_err());
    let mut j = Journal::from_data(&data);
    j.check_data(&data, 0, b"\r\n").unwrap();
    assert_eq!(j.events(), 1);
}

#[test]
fn every_small_mixed_sequence_agrees_with_direct_replay() {
    let a = code(Arc::from(PAIR));
    let b = SharedData::check(Arc::from(PAIR), dense()).unwrap();
    let r = a.view();
    let v = r.bind(Profile::Ef01, Abi::Windows, IMAGE).unwrap();
    // Per step, flip implementation or stay, and choose one of three bytes.
    for mut path in 0..6usize.pow(5) {
        let mut input = [0u8; 5];
        let mut j = Journal::from_data(&b);
        let mut active = false;
        for i in 0..5 {
            input[i] = b"\r\n!"[path % 3];
            if path % 6 >= 3 {
                active = !active;
                j = if active {
                    j.retarget_code(&a)
                } else {
                    j.retarget_data(&b)
                }
                .unwrap();
            }
            let data = &input[i..=i];
            if active {
                j.check(&v, i as u64, data, |req| Some(pair(req.seed, req.input)))
                    .unwrap();
            } else {
                j.check_data(&b, i as u64, data).unwrap();
            }
            let answer = pair(0, &input[..=i]);
            assert_eq!(j.offset(), (i + 1) as u64);
            assert_eq!(j.events(), answer & 0xffff_ffff);
            assert_eq!(u64::from(j.state()), answer >> 32);
            path /= 6;
        }
    }
}
