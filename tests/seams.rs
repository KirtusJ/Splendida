use splendida::fold::{
    seams::{Cuts, Error},
    Table,
};

fn table(n: usize, a: &[u8], events: usize) -> Vec<u8> {
    let mut out = b"FT01".to_vec();
    out.push((n - 1) as u8);
    for i in 0..n {
        let p = [a[2 * i], ((events >> (2 * i)) & 1) as u8];
        let q = [a[2 * i + 1], ((events >> (2 * i + 1)) & 1) as u8];
        if p != q {
            out.push(126);
            out.extend(p)
        }
        out.push(255);
        out.extend(q);
    }
    out
}

#[test]
fn unreachable_row_and_nonconstant_events() {
    // State 2 is unreachable from 0 or 1 but disproves global independence.
    let raw = table(3, &[0, 1, 0, 1, 2, 0], 0b000110);
    let c = Cuts::derive(&raw, 0).unwrap();
    assert_eq!(c.policy(), raw);
    assert_eq!(c.after(&[]), 0);
    assert_eq!(c.after(&[255, 253]), 1);
    let t = Table::parse(&raw).unwrap();
    assert_ne!(t.step(0, 0).unwrap().event, t.step(1, 0).unwrap().event);
    assert!(matches!(Cuts::derive(&raw, 2), Err(Error::Conflict { .. })));
    assert!(matches!(Cuts::derive(&raw, 3), Err(Error::State)));
    assert!(matches!(
        Cuts::derive(&raw[..raw.len() - 1], 0),
        Err(Error::Table)
    ));
}

#[test]
fn all_three_state_two_class_transition_graphs() {
    let mut good = 0;
    let mut bad = 0;
    for code in 0..3usize.pow(6) {
        let mut cursor = code;
        let a: [u8; 6] = core::array::from_fn(|_| {
            let k = cursor % 3;
            cursor /= 3;
            k as u8
        });
        let raw = table(3, &a, code);
        let next = |s: u8, x: u8| a[2 * usize::from(s) + usize::from(x > 126)];
        for s in 0..3 {
            match Cuts::derive(&raw, s) {
                Ok(c) => {
                    good += 1;
                    // Direct execution of all words up to length eight.
                    assert_eq!(c.after(&[]), s);
                    for mask in 0..256 {
                        let mut word = [0; 8];
                        let mut state = s;
                        for j in 0..8 {
                            word[j] = if mask & (1 << j) == 0 { 126 } else { 127 };
                            state = next(state, word[j]);
                            assert_eq!(c.after(&word[..=j]), state);
                        }
                    }
                }
                Err(Error::Conflict {
                    first,
                    last,
                    short,
                    long,
                }) => {
                    bad += 1;
                    assert_eq!(next(s, last), short);
                    assert_eq!(next(next(s, first), last), long);
                    assert_ne!(short, long);
                }
                e => panic!("unexpected {e:?}"),
            }
        }
    }
    // For each start there are 81 constant self rows, 6*9 rows
    // touching one other state, and 2 permutations touching both.
    assert_eq!((good, bad), (411, 1776));
}

#[test]
fn last_byte_and_full_alphabet() {
    let mut raw = b"FT01\xff".to_vec();
    for s in 0u8..=255 {
        for b in 0u8..=255 {
            raw.extend([b, b, u8::from(b == s)])
        }
    }
    let c = Cuts::derive(&raw, 253).unwrap();
    assert_eq!(c.after(&[]), 253);
    assert_eq!(c.after(&[254, 255]), 255);
    let n = raw.len();
    raw[n - 2] = 254;
    assert!(matches!(
        Cuts::derive(&raw, 253),
        Err(Error::Conflict {
            first: 255,
            last: 255,
            short: 255,
            long: 254
        })
    ));
}
