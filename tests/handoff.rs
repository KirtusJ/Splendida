use splendida::cascade::{check, Inputs};
use splendida::handoff::{begin, Error, Handoff};

// Offline alarm log. The event is a zero sample. Distinguish clear/off,
// clear/on and zero/on. The state of an unseen latch is not a command.
fn table(rows: usize, step: impl Fn(u8, u8) -> (u8, bool)) -> Vec<u8> {
    let mut t = b"FT01".to_vec();
    t.push((rows - 1) as u8);
    for i in 0..rows {
        for x in 0..=255 {
            let p = step(i as u8, x);
            if x == 255 || p != step(i as u8, x + 1) {
                t.extend_from_slice(&[x, p.0, u8::from(p.1)]);
            }
        }
    }
    t
}
fn latch(s: u8, x: u8) -> u8 {
    match x {
        0 => 2,
        1..=4 => 1,
        5..=7 => u8::from(s != 0),
        _ => 0,
    }
}

fn map(n: usize, k: usize, m: impl Fn(u8) -> u8) -> Vec<u8> {
    let mut p = b"FC01".to_vec();
    p.extend([0, (n - 1) as u8, (k - 1) as u8]);
    p.extend((0..n).map(|i| m(i as u8)));
    p
}

#[test]
fn latch_log() {
    let left = table(1, |_, x| (0, x == 0));
    let a = table(3, |s, x| (latch(s, x), false));
    let b = table(3, |s, x| (latch(s, x), true));
    let compact = table(2, |_, x| (u8::from(x == 0), x == 0));
    let full = table(3, |s, x| (latch(s, x), x == 0));
    let c = map(3, 2, |s| u8::from(s == 2));
    let f = map(3, 3, |s| s);
    let input = Inputs {
        left: &left,
        clear: &a,
        raised: &b,
    };
    let source = check(input, &compact, &c).unwrap();
    let target = check(input, &full, &f).unwrap();
    for (obs, want) in [(vec![4u8, 8, 6], 1), (vec![8, 4, 6], 0), (vec![0, 7], 2)] {
        let Handoff::Pending(p) = begin(&source, 0, &target).unwrap() else {
            panic!()
        };
        assert_eq!(p.possible().collect::<Vec<_>>(), [0, 1]);
        let u = p.advance(&[6; 10000]).unwrap();
        assert!(u.rest.is_empty());
        assert_eq!((u.consumed, u.events), (10000, 0));
        let Handoff::Pending(p) = u.outcome else {
            panic!()
        };
        let v = p.advance(&obs).unwrap();
        assert_eq!(v.rest, &obs[1..]);
        assert_eq!((v.consumed, v.events), (1, usize::from(want == 2)));
        let Handoff::Ready(z) = v.outcome else {
            panic!()
        };
        assert_eq!(z.class(), want);
        let end = v.rest.iter().fold(z.class(), |s, &x| latch(s, x));
        assert_eq!(end, if obs[0] == 4 { 0 } else { 1 });
    }
    for class in 0..3 {
        let Handoff::Ready(r) = begin(&target, class, &source).unwrap() else {
            panic!()
        };
        assert_eq!(r.class(), u8::from(class == 2));
    }
    let Handoff::Ready(z) = begin(&source, 1, &target).unwrap() else {
        panic!()
    };
    assert_eq!(z.class(), 2);
    assert_eq!(
        begin(&source, 2, &target).unwrap_err(),
        Error::UnknownSource
    );
    // Distinct data in an unused mode: same target bytes, still refuse.
    let mut alt = a.clone();
    alt[7] = 1;
    let other = check(
        Inputs {
            clear: &alt,
            ..input
        },
        &full,
        &f,
    )
    .unwrap();
    assert_eq!(
        begin(&source, 0, &other).unwrap_err(),
        Error::DifferentCircuit
    );
}

#[test]
fn high_bits_and_last_state() {
    let left = table(1, |_, _| (0, false));
    let tick = table(256, |s, x| (s.saturating_add(1), x == 0));
    let one = table(1, |_, x| (0, x == 0));
    let truncate = map(256, 1, |_| 0);
    let identity = map(256, 256, |s| s);
    let input = Inputs {
        left: &left,
        clear: &tick,
        raised: &tick,
    };
    let old = check(input, &one, &truncate).unwrap();
    let new = check(input, &tick, &identity).unwrap();
    let Handoff::Pending(mut p) = begin(&old, 0, &new).unwrap() else {
        panic!()
    };
    for i in 0..254 {
        assert_eq!(
            p.possible().collect::<Vec<_>>(),
            (i..=255).collect::<Vec<u8>>()
        );
        let next = p.advance(&[0]).unwrap();
        assert_eq!((next.events, next.consumed), (1, 1));
        assert!(next.rest.is_empty());
        let Handoff::Pending(q) = next.outcome else {
            panic!()
        };
        p = q;
    }
    assert!(p.possible().eq([254, 255]));
    let z = p.advance(&[0, 0, 0]).unwrap();
    let Handoff::Ready(k) = z.outcome else {
        panic!()
    };
    assert_eq!(
        (k.class(), z.consumed, z.events, z.rest),
        (255, 1, 1, &[0, 0][..])
    );
}

#[test]
fn crossing_partitions() {
    // A source with two preimages can still have a unique destination
    // when the latter forgets both. Elsewhere the partitions cross.
    let left = table(1, |_, _| (0, false));
    let six = table(6, |i, _| (i, false));
    let three = table(3, |i, _| (i, false));
    let f = map(6, 3, |s| s / 2);
    let g = map(6, 3, |s| [0, 0, 1, 2, 1, 2][s as usize]);
    let inputs = Inputs {
        left: &left,
        clear: &six,
        raised: &six,
    };
    let src = check(inputs, &three, &f).unwrap();
    let dst = check(inputs, &three, &g).unwrap();
    let Handoff::Ready(z) = begin(&src, 0, &dst).unwrap() else {
        panic!()
    };
    assert_eq!(z.class(), 0);
    let Handoff::Pending(ghost) = begin(&src, 2, &dst).unwrap() else {
        panic!()
    };
    assert!(ghost.possible().eq([1, 2]));
    let unchanged = ghost.advance(&[]).unwrap();
    let Handoff::Pending(q) = unchanged.outcome else {
        panic!()
    };
    assert!(q.possible().eq([1, 2]));
    assert_eq!(unchanged.consumed, 0);
}

#[test]
fn all_tiny_forward_images() {
    // Independent vector of starts. Codomain equals the finer domain.
    // Restricted-growth strings give all five partitions on three points.
    let left = table(1, |_, _| (0, false));
    let id = map(3, 3, |s| s);
    let mut checked = 0;
    for code in 0u32..729 {
        let op = |s: u8, x: u8| -> (u8, bool) {
            (
                ((code / 3u32.pow(u32::from(2 * s + (x & 1)))) % 3) as u8,
                x % 2 == 1,
            )
        };
        let detail = table(3, op);
        let inputs = Inputs {
            left: &left,
            clear: &detail,
            raised: &detail,
        };
        let dst = check(inputs, &detail, &id).unwrap();
        for f in [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2]] {
            let k = usize::from(*f.iter().max().unwrap()) + 1;
            let labels = map(3, k, |s| f[s as usize]);
            let quotient = table(k, |i, x| {
                let state = f.iter().position(|&c| c == i).unwrap() as u8;
                let (j, b) = op(state, x);
                (f[j as usize], b)
            });
            let Ok(src) = check(inputs, &quotient, &labels) else {
                continue;
            };
            for start in 0..k as u8 {
                let starts = (0..3)
                    .filter(|&s| f[s as usize] == start)
                    .collect::<Vec<u8>>();
                for bits in 0u8..32 {
                    let word: Vec<u8> = (0..5).map(|i| (bits >> i) & 1).collect();
                    let mut live = starts.clone();
                    let mut length = 0;
                    while length < 5 && !live.iter().all(|&s| s == live[0]) {
                        for s in &mut live {
                            *s = op(*s, word[length]).0;
                        }
                        length += 1;
                    }
                    live.sort_unstable();
                    live.dedup();
                    let start_state = begin(&src, start, &dst).unwrap();
                    let decision = match start_state {
                        Handoff::Ready(_) => {
                            assert_eq!(length, 0);
                            start_state
                        }
                        Handoff::Pending(p) => {
                            let r = p.advance(&word).unwrap();
                            assert_eq!(r.consumed, length);
                            assert_eq!(r.rest, &word[length..]);
                            assert_eq!(
                                r.events,
                                word[..length].iter().map(|&x| x as usize).sum::<usize>()
                            );
                            r.outcome
                        }
                    };
                    match decision {
                        Handoff::Ready(s) => assert_eq!(live, [s.class()]),
                        Handoff::Pending(p) => {
                            assert!(live.len() > 1);
                            assert!(p.possible().eq(live))
                        }
                    }
                    checked += 1;
                }
            }
        }
    }
    println!("valid state/word cases {checked}");
    assert!(checked > 90000);
}
