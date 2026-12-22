//! All images are data. The callbacks return independently specified words.
use splendida::fold::{
    stream::{ChangeError, Failure, History},
    Abi, Checked, Profile, Retained,
};

const PAIR: &[u8; 60] = include_bytes!("../examples/fold/pair-windows.bin");
const MAP: &[u8] = include_bytes!("../examples/fold/pair-windows.sf01");
const CRLF: &[u8] = include_bytes!("../examples/fold/crlf.ft01");

fn pair_policy(a: u8, b: u8) -> Vec<u8> {
    let mut out = b"FT01\x01".to_vec();
    for q in 0..=1 {
        let cell = |x| (u8::from(x == a), u8::from(q == 1 && x == b));
        for x in 0..=u8::MAX {
            let (next, event) = cell(x);
            if x == 255 || cell(x + 1) != (next, event) {
                out.extend([x, next, event]);
            }
        }
    }
    out
}

fn pair(table: &[u8], a: u8, b: u8) -> Retained<'_> {
    let mut image = *PAIR;
    image[39] = a;
    image[25] = b;
    Retained::check(Profile::Ef01, Abi::Windows, &image, table, MAP).unwrap()
}

fn view<'a>(keep: &'a Retained<'_>) -> Checked<'a> {
    keep.bind(keep.profile(), keep.abi(), keep.image()).unwrap()
}

fn progress(h: &History<'_>) -> (u64, u64, u8) {
    (h.offset(), h.events(), h.state())
}

fn push(h: &mut History<'_>, keep: &Retained<'_>, input: &[u8], delta: u32, end: u8) {
    let code = view(keep);
    let seed = code.encode(h.state()).unwrap();
    let raw = code.encode(end).unwrap();
    let (at, count, _) = progress(h);
    h.check(&code, at, input, |r| {
        assert_eq!((r.input, r.seed), (input, seed));
        Some(u64::from(delta) | (u64::from(raw) << 32))
    })
    .unwrap();
    assert_eq!(
        progress(h),
        (at + input.len() as u64, count + u64::from(delta), end)
    );
}

#[test]
fn change_only_unobserved_edges_and_keep_the_source_usable() {
    let old = pair(CRLF, 13, 10);
    let table = pair_policy(13, b'!');
    let new = pair(&table, 13, b'!');
    let mask = Retained::check(
        Profile::Ef01,
        Abi::SystemV,
        include_bytes!("../examples/fold/mask-sysv.bin"),
        CRLF,
        include_bytes!("../examples/fold/mask-sysv.sf01"),
    )
    .unwrap();
    let code = view(&old);
    let mut h = History::new(&code).unwrap();
    assert_eq!(progress(&h.retarget(&new).unwrap()), (0, 0, 0));
    // Both possible second bytes have appeared, but only in state 0.
    push(&mut h, &old, b"\n!\r", 0, 1);
    push(&mut h, &mask, b"", 0, 1);
    let mut changed = h.retarget(&new).unwrap();
    assert_eq!(progress(&changed), (3, 0, 1));
    assert_eq!(changed.table(), table);
    push(&mut changed, &new, b"!", 1, 0);
    assert_eq!(
        changed.retarget(&old).unwrap_err(),
        ChangeError::Event {
            state: 1,
            byte: b'!',
            before: true,
            after: false
        }
    );
    push(&mut h, &mask, b"\n", 1, 0);
    assert_eq!(h.table(), CRLF);
}

#[test]
fn rejected_chunks_and_abandoned_changes_leave_no_observations() {
    let old = pair(CRLF, 13, 10);
    let table = pair_policy(13, 11);
    let new = pair(&table, 13, 11);
    let mut h = History::from_retained(&old).unwrap();
    push(&mut h, &old, b"\r", 0, 1);
    assert_eq!(
        h.check(&view(&new), 1, b"\n", |_| panic!()),
        Err(Failure::DifferentTable)
    );
    assert_eq!(
        h.check(&view(&old), 0, b"\n", |_| panic!()),
        Err(Failure::Position)
    );
    for (word, expected) in [
        (None, Failure::Unavailable),
        (Some(1 << 40), Failure::ReservedBits),
        (Some(255 << 32), Failure::UnknownState),
        (Some(2), Failure::ImpossibleCount),
        (Some(0), Failure::Disagreement),
        (Some((1 << 32) | 1), Failure::Disagreement),
    ] {
        assert_eq!(h.check(&view(&old), 1, b"\n", |_| word), Err(expected));
        assert_eq!(progress(&h), (1, 0, 1));
        // Recording (1, LF) on a failed replay would prohibit this change.
        let staged = h.retarget(&new).unwrap();
        assert_eq!(progress(&staged), (1, 0, 1));
    }
    push(&mut h, &old, b"\n", 1, 0);
    assert!(matches!(h.retarget(&new), Err(ChangeError::Event { .. })));
    push(&mut h, &old, b"\r\n", 1, 0);
}

#[test]
fn same_count_and_terminal_state_do_not_hide_moved_events() {
    let old = pair(CRLF, 13, 10);
    let table = pair_policy(13, b'!');
    let new = pair(&table, 13, b'!');
    let mut h = History::from_retained(&old).unwrap();
    let mut other = History::from_retained(&new).unwrap();
    let bytes = b"\r\n\r!";
    push(&mut h, &old, bytes, 1, 0);
    push(&mut other, &new, bytes, 1, 0);
    assert_eq!(progress(&h), progress(&other));
    assert_eq!(
        h.retarget(&new).unwrap_err(),
        ChangeError::Event {
            state: 1,
            byte: 10,
            before: true,
            after: false
        }
    );
}

#[test]
fn identical_event_trace_and_endpoint_can_still_require_a_split() {
    // The first policy stays in 1 after any byte. The second visits
    // 1, 0, 1. Neither emits, and the two final states are identical.
    let always_one = Retained::check(
        Profile::Ef01,
        Abi::Windows,
        include_bytes!("../examples/observation/zeros.bin"),
        b"FT01\x01\0\x01\x01\xff\x01\0\0\x01\x01\xff\x01\0",
        MAP,
    )
    .unwrap();
    let crlf = pair(CRLF, 13, 10);
    let mut h = History::from_retained(&always_one).unwrap();
    let mut other = History::from_retained(&crlf).unwrap();
    push(&mut h, &always_one, b"\rA\r", 0, 1);
    push(&mut other, &crlf, b"\rA\r", 0, 1);
    assert_eq!(progress(&h), progress(&other));
    assert_eq!(
        h.retarget(&crlf).unwrap_err(),
        ChangeError::Split {
            state: 1,
            first: 1,
            second: 0
        }
    );
}

#[test]
fn compare_short_prefixes_to_direct_event_positions_and_state_constraints() {
    let pairs = [*b"aa", *b"ab", *b"ba", *b"bb"];
    let tables = pairs.map(|[a, b]| pair_policy(a, b));
    let codes = std::array::from_fn::<_, 4, _>(|i| pair(&tables[i], pairs[i][0], pairs[i][1]));
    let mut buf = [0; 5];
    for len in 0..=buf.len() {
        for mut n in 0..3usize.pow(len as u32) {
            for b in &mut buf[..len] {
                *b = b"abc"[n % 3];
                n /= 3;
            }
            let input = &buf[..len];
            for (old, code) in pairs.iter().zip(&codes) {
                let count = input.windows(2).filter(|&p| p == old).count() as u32;
                let end = u8::from(input.last() == Some(&old[0]));
                let mut h = History::from_retained(code).unwrap();
                push(&mut h, code, input, count, end);
                for (new, to) in pairs.iter().zip(&codes) {
                    let events_match = input.windows(2).all(|p| (p == old) == (p == new));
                    // If the marker changes, seeing the new one would
                    // force old reset to map to target state 1 as well.
                    let functional = old[0] == new[0] || !input.contains(&new[0]);
                    let change = h.retarget(to);
                    assert_eq!(change.is_ok(), events_match && functional);
                    if let Ok(next) = change {
                        let end = u8::from(input.last() == Some(&new[0]));
                        assert_eq!(progress(&next), (len as u64, u64::from(count), end));
                    }
                }
            }
        }
    }
}

fn one_state(table: &[u8], key: u8) -> Retained<'_> {
    let mut image = *include_bytes!("../examples/observation/zeros.bin");
    image[22] = key;
    image[36] = 0;
    Retained::check(Profile::Ef01, Abi::Windows, &image, table, b"SF01\x02\0\0").unwrap()
}

#[test]
fn merging_rows_unions_their_edges_and_a_later_split_is_refused() {
    let old = pair(CRLF, 13, 10);
    let zeros = one_state(include_bytes!("../examples/observation/zeros.ft01"), 0);
    let count_a = one_state(b"FT01\0@\0\0A\0\x01\xff\0\0", b'A');
    let mut h = History::from_retained(&old).unwrap();
    push(&mut h, &old, b"\rA\r", 0, 1);
    let mut joined = h.retarget(&zeros).unwrap();
    assert_eq!(progress(&joined), (3, 0, 0));
    // The A observation came from old row 1, now merged into 0.
    assert_eq!(
        joined.retarget(&count_a).unwrap_err(),
        ChangeError::Event {
            state: 0,
            byte: b'A',
            before: false,
            after: true
        }
    );
    // Both traces are all false. The old CR edge now revisits reset,
    // which cannot map to both 0 and 1 in the two-state policy.
    assert_eq!(
        joined.retarget(&old).unwrap_err(),
        ChangeError::Split {
            state: 0,
            first: 0,
            second: 1
        }
    );
    push(&mut joined, &zeros, b"\0", 1, 0);
}

#[test]
fn every_bitmap_boundary_including_the_high_bit() {
    for x in [0, 63, 64, 127, 128, 191, 192, 255] {
        let table = pair_policy(13, x);
        let other = pair_policy(13, x ^ 1);
        let old = pair(&table, 13, x);
        let new = pair(&other, 13, x ^ 1);
        let mut h = History::from_retained(&old).unwrap();
        push(&mut h, &old, &[13, x], 1, 0);
        assert_eq!(
            h.retarget(&new).unwrap_err(),
            ChangeError::Event {
                state: 1,
                byte: x,
                before: true,
                after: false
            }
        );
    }
}

#[test]
fn full_graph_consecutive_changes_and_program_retirement() {
    // The epoch image counts wraps of an 8-bit counter. Negating its
    // logical names changes the checked table and maps 255 to 1.
    let image = include_bytes!("../examples/observation/epoch.bin");
    let normal = include_bytes!("../examples/observation/epoch.ft01");
    let mut reverse = b"FT01\xff".to_vec();
    let mut map = b"SF01\x02\xff".to_vec();
    let mut reversed_map = map.clone();
    for q in 0..=u8::MAX {
        reverse.extend([255, q.wrapping_sub(1), u8::from(q == 1)]);
        map.push(q);
        reversed_map.push(q.wrapping_neg());
    }
    let old = Retained::check(Profile::Ef01, Abi::Windows, image, normal, &map).unwrap();
    let mut back = {
        let new =
            Retained::check(Profile::Ef01, Abi::Windows, image, &reverse, &reversed_map).unwrap();
        let mut h = History::from_retained(&old).unwrap();
        let all: Vec<u8> = (0..=u8::MAX).flat_map(|x| [x; 256]).collect();
        push(&mut h, &old, &all, 256, 0);
        push(&mut h, &old, &[255; 255], 0, 255);
        let changed = h.retarget(&new).unwrap();
        assert_eq!(progress(&changed), (65536 + 255, 256, 1));
        changed.retarget(&old).unwrap()
    };
    drop(reverse);
    assert_eq!(progress(&back), (65536 + 255, 256, 255));
    push(&mut back, &old, &[255], 1, 0);
}
