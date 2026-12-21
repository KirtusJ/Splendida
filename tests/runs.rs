use splendida::fold::runs::{Contraction, Error};

// Enumerate all subsets of four actual symbols. Every other symbol emits
// from a self-loop, so it must be protected. The oracle compares 1- and
// 2-byte executions directly without classifying columns by their images.
#[test]
fn minimum_against_every_subset() {
    use splendida::fold::runs::minimum;
    let mut strict = 0;
    for code in 0..65536u32 {
        let cell = |s: u8, x: u8| ((code >> (2 * (s * 4 + x))) & 3) as u8;
        let mut ft = b"FT01\x01".to_vec();
        for s in 0..=1 {
            for x in 0..4 {
                let value = cell(s, x);
                let next = if x == 3 { s + 2 } else { cell(s, x + 1) };
                if value != next {
                    ft.extend([x, value & 1, value >> 1]);
                }
            }
            ft.extend([255, s, 1]);
        }
        let mut high = 0;
        for q in 0..16u32 {
            let active = |x: u8| (q >> x) & 1 != 0;
            let ok = (0..=1).all(|s| {
                (0..4).filter(|&x| active(x)).all(|x| {
                    let via = cell(s, x) & 1;
                    (0..4).filter(|&y| active(y)).all(|y| cell(via, y) == via)
                })
            });
            if ok {
                high = high.max(q.count_ones())
            }
        }
        let witness = minimum(&ft).unwrap();
        assert_eq!(witness.special().len(), 256 - high as usize, "{code}");
        if high > 0 && high < 4 {
            strict += 1;
        }
    }
    println!("65536 machines over 4 variable symbols, {strict} nontrivial optima");
}
#[test]
fn equal_size_prefers_earliest_ordinary() {
    // The two constant destinations are incompatible, each with 128 symbols.
    let binary = b"FT01\x01\x7f\0\0\xff\x01\0\x7f\0\0\xff\x01\0";
    let marked = splendida::fold::runs::minimum(binary).unwrap();
    assert_eq!(marked.special(), (128..=255u8).collect::<Vec<_>>());
    let all = b"FT01\0\xff\0\x01";
    assert_eq!(
        splendida::fold::runs::minimum(all).unwrap().special().len(),
        256
    );
    let none = b"FT01\0\xff\0\0";
    assert!(splendida::fold::runs::minimum(none)
        .unwrap()
        .special()
        .is_empty());
}

// Two distinguished byte classes, 0 and 1..255. Each cell is two bits.
// This evaluator uses no policy decoder from the library.
fn trans(code: u8, s: u8, x: u8) -> (u8, u8) {
    let bit = 2 * (2 * s + u8::from(x != 0));
    ((code >> bit) & 1, (code >> (bit + 1)) & 1)
}
fn eval(code: u8, mut s: u8, data: &[u8]) -> (u8, usize) {
    let mut n = 0;
    for &x in data {
        let (next, e) = trans(code, s, x);
        n += usize::from(e);
        s = next
    }
    (s, n)
}
fn table(code: u8) -> Vec<u8> {
    let mut out = b"FT01\x01".to_vec();
    for s in 0..=1 {
        let a = trans(code, s, 0);
        let b = trans(code, s, 1);
        if a != b {
            out.extend([0, a.0, a.1])
        }
        out.extend([255, b.0, b.1]);
    }
    out
}
#[test]
fn all_two_state_two_class_machines() {
    let mut successes = 0;
    let mut failures = 0;
    let mut comparisons = 0;
    for code in 0..=255 {
        let ft = table(code);
        for sel in 0..4 {
            let mark = |x: u8| sel & (1 << u8::from(x != 0)) != 0;
            let set: Vec<u8> = (0..=255).filter(|&x| mark(x)).collect();
            let good = (0..=1).all(|s| {
                (0..=1).all(|a| {
                    (0..=1).all(|b| {
                        mark(a) || mark(b) || eval(code, s, &[a, b]) == eval(code, s, &[a])
                    })
                })
            });
            match Contraction::derive(&ft, &set) {
                Ok(law) => {
                    successes += 1;
                    assert!(good);
                    assert_eq!(law.policy(), ft);
                    for j in 0..=255 {
                        assert_eq!(law.special(j), mark(j))
                    }
                    for len in 0..=6 {
                        for i in 0..1 << len {
                            let full: Vec<_> = (0..len)
                                .map(|k| if i & (1 << k) == 0 { 0 } else { 255 })
                                .collect();
                            let mut expected = vec![];
                            for (j, &b) in full.iter().enumerate() {
                                if j == 0 || mark(b) || mark(full[j - 1]) {
                                    expected.push(b)
                                }
                            }
                            assert!(law.check(&full, &expected));
                            assert_eq!(law.reduce(&full).collect::<Vec<_>>(), expected);
                            for s in 0..=1 {
                                assert_eq!(eval(code, s, &full), eval(code, s, &expected));
                                comparisons += 1;
                            }
                        }
                    }
                }
                Err(Error::Pair {
                    start,
                    first,
                    second,
                    via,
                    end,
                    extra,
                }) => {
                    failures += 1;
                    assert!(!good && !mark(first) && !mark(second));
                    assert_eq!(trans(code, start, first).0, via);
                    assert_eq!(trans(code, via, second), (end, u8::from(extra)));
                    assert_ne!(
                        eval(code, start, &[first]),
                        eval(code, start, &[first, second])
                    );
                }
                Err(e) => panic!("{e:?}"),
            }
        }
    }
    assert_eq!(successes + failures, 1024);
    println!(
        "classifications {successes} accepted {failures} refused, {comparisons} run comparisons"
    );
}

#[test]
fn the_first_ordinary_symbol_has_meaning() {
    // State zero enters one of two different silent fixed points.
    // Arrival at state 1 also emits an event. Emptying this run or using a
    // single fixed representative for all first bytes is wrong.
    let ft = b"FT01\x02\x00\x01\x01\xff\x02\x00\xff\x01\x00\xff\x02\x00";
    let c = Contraction::derive(ft, &[]).unwrap();
    assert!(c.check(&[0, 1, 1], &[0]));
    assert!(c.check(&[0, 1, 1], &[0, 1, 1]));
    for wrong in [&[][..], &[1], &[0, 1], &[0, 1, 1, 1]] {
        assert!(!c.check(&[0, 1, 1], wrong));
    }
    assert!(c.check(&[1, 0], &[1]));
    assert!(c.check(&[], &[]));
    assert!(!c.check(&[], &[0]));
}

#[test]
fn refuse_noncanonical_and_truncated_inputs() {
    let ft = table(0);
    for bad in [vec![2, 1], vec![1, 1], vec![1; 257]] {
        assert!(matches!(
            Contraction::derive(&ft, &bad),
            Err(Error::Alphabet)
        ))
    }
    for n in 0..ft.len() {
        assert!(matches!(
            Contraction::derive(&ft[..n], &[]),
            Err(Error::Table)
        ))
    }
    let mut wide = b"FT01\xff".to_vec();
    for s in 0..=255 {
        wide.extend([255, s, 0]);
    }
    let policy = Contraction::derive(&wide, &[0, 63, 64, 127, 128, 191, 192, 255]).unwrap();
    assert!(policy.check(&[1, 2, 63, 64, 77, 88, 255], &[1, 63, 64, 77, 255]));
    *wide.last_mut().unwrap() = 1;
    assert!(matches!(
        Contraction::derive(&wide, &[]),
        Err(Error::Pair {
            start: 255,
            via: 255,
            extra: true,
            ..
        })
    ));
}
