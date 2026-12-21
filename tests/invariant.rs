use splendida::invariant::{check, explore, Next, Rejection, SearchError};

#[test]
fn missing_branch_and_false_termination() {
    let honest = |s| match s {
        0 => Ok(Next::Both(1, 2)),
        1 => Ok(Next::Stop),
        _ => Err("forbidden"),
    };
    assert_eq!(check(0, &[], honest), Err(Rejection::MissingStart));
    assert_eq!(
        check(0, &[0, 1], honest),
        Err(Rejection::MissingEdge { from: 0, to: 2 })
    );
    assert_eq!(
        check(0, &[0, 1, 2], honest),
        Err(Rejection::Local {
            at: 2,
            reason: "forbidden"
        })
    );
    // A false model can pass on exactly the same evidence.
    let omitted = |s| if s == 0 { Ok(Next::One(1)) } else { honest(s) };
    assert_eq!(check(0, &[0, 1], omitted), Ok(()));
    let collapsed = |s| if s == 2 { Ok(Next::Stop) } else { honest(s) };
    assert_eq!(check(0, &[0, 1, 2], collapsed), Ok(()));
    // A bad state listed but unreachable still invalidates that list.
    assert_eq!(check(1, &[1, 1], honest), Ok(()));
    assert!(check(1, &[1, 2], honest).is_err());
}

#[test]
fn capacity_is_not_a_refutation() {
    let step = |s| match s {
        0 => Ok(Next::Both(1, 1)),
        1 => Ok(Next::Both(0, 2)),
        _ => Err(7),
    };
    for n in 0..3 {
        let mut buf = [9; 3];
        assert_eq!(explore(0, &mut buf[..n], step), Err(SearchError::Capacity));
    }
    assert_eq!(
        explore(0, &mut [0; 3], step),
        Err(SearchError::Local { at: 2, reason: 7 })
    );
    assert_eq!(
        explore(0, &mut [0; 1], |s| Ok::<_, ()>(Next::Both(s, s))),
        Ok(&[0][..])
    );
    assert_eq!(
        explore(0, &mut [0; 80], |s| Ok::<_, ()>(Next::One(s + 1))),
        Err(SearchError::Capacity)
    );
}

const N: usize = 4;
const ALPHABET: usize = 2 + N + N * N;
type Bits = u8;

// Encode all outcomes including ordered pairs, repeated targets and stops.
// The oracle below reads these numeric labels directly.
fn outcome(i: usize) -> Result<Next<usize>, ()> {
    match i {
        0 => Err(()),
        1 => Ok(Next::Stop),
        2..=5 => Ok(Next::One(i - 2)),
        _ => Ok(Next::Both((i - 6) / N, (i - 6) % N)),
    }
}

fn edge_mask(i: usize) -> Bits {
    if i < 2 {
        0
    } else if i < 2 + N {
        1 << (i - 2)
    } else {
        let pair = i - 2 - N;
        (1 << (pair >> 2)) | (1 << (pair & 3))
    }
}

fn bitset(v: &[usize]) -> Bits {
    v.iter().fold(0, |set, &i| set | (1 << i))
}

#[test]
fn complete_four_state_domain() {
    let lists: Vec<Vec<usize>> = (0..1 << N)
        .map(|mask| (0..N).filter(|&i| mask & (1 << i) != 0).collect())
        .collect();
    let mut accept = 0u64;
    let mut rejected = 0u64;
    let mut searches = 0u64;
    for id in 0..ALPHABET.pow(N as u32) {
        let table: [usize; N] = std::array::from_fn(|i| id / ALPHABET.pow(i as u32) % ALPHABET);
        let step = |i| outcome(table[i]);
        let edges = table.map(edge_mask);
        let mut bad = 0;
        for (i, &v) in table.iter().enumerate() {
            if v == 0 {
                bad |= 1u8 << i;
            }
        }
        // Directed reflexive transitive closure by intermediate vertices.
        let mut reach = edges;
        for (i, row) in reach.iter_mut().enumerate() {
            *row |= 1 << i;
        }
        for via in 0..N {
            for i in 0..N {
                if reach[i] & (1 << via) != 0 {
                    reach[i] |= reach[via];
                }
            }
        }
        for (start, &active) in reach.iter().enumerate() {
            searches += 1;
            match explore(start, &mut [0; N], step) {
                Ok(states) => {
                    assert_eq!(active & bad, 0);
                    assert_eq!(bitset(states), active);
                    assert_eq!(states.len(), active.count_ones() as usize);
                    assert_eq!(check(start, states, step), Ok(()));
                }
                Err(SearchError::Local { at, .. }) => assert_ne!(active & bad & (1 << at), 0),
                Err(SearchError::Capacity) => panic!("incorrect capacity"),
            }
            for (mask, list) in lists.iter().enumerate() {
                let mask = mask as Bits;
                let closure = list.iter().fold(0, |m, &i| m | reach[i]);
                let valid = active & !mask == 0 && closure == mask && bad & mask == 0;
                assert_eq!(
                    check(start, list, step).is_ok(),
                    valid,
                    "{id} {start} {mask}"
                );
                if valid {
                    accept += 1;
                } else {
                    rejected += 1;
                }
            }
        }
    }
    assert_eq!(searches, 937_024);
    assert_eq!(accept + rejected, 14_992_384);
    // For a k-element list: k choices of start, 1+k+k² valid labels per
    // listed state, and 22 independent choices at each state outside.
    let independent = (1..=N)
        .map(|k| {
            [1, 4, 6, 4, 1][k] * k * (1 + k + k * k).pow(k as u32) * ALPHABET.pow((N - k) as u32)
        })
        .sum::<usize>();
    assert_eq!(accept, independent as u64);
    println!("four states: {searches} searches, {accept} accepted lists, {rejected} rejected");
}
