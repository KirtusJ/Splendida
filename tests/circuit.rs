use splendida::fold::circuit::{check, Error, Graph, Node, CELLS, MAX_NODES, MAX_REGISTERS};

fn choice(xor: u8) -> Vec<u8> {
    let mut p = b"FT01\x07".to_vec();
    for q in 0..8 {
        p.extend_from_slice(&[0, q, 0, 255, q ^ xor, 1]);
    }
    p
}
fn cells(xor: u8) -> [u8; CELLS] {
    core::array::from_fn(|i| {
        if i < 8 {
            (i as u8) << 3
        } else {
            (((i & 7) as u8 ^ xor) << 3) | 64
        }
    })
}

const A: Node = Node {
    gate: 0,
    seed: 9,
    input: 0,
};
const B: Node = Node {
    gate: 1,
    seed: 9,
    input: 0,
};
// One register at slot 9. Two equal calls, then consume the state of one
// and the event of the other. Two observable pins deliberately repeat.
const CALLS: [Node; 4] = [
    A,
    B,
    A,
    Node {
        gate: 1,
        seed: 10,
        input: 15,
    },
];
const SOURCE: Graph<'static> = Graph {
    registers: 1,
    calls: &CALLS,
    outputs: &[16, 13, 17, 17],
};
const PLAN: [Node; 3] = [
    B,
    A,
    Node {
        gate: 1,
        seed: 12,
        input: 13,
    },
];
const TARGET: Graph<'static> = Graph {
    registers: 1,
    calls: &PLAN,
    outputs: &[14, 11, 15, 15],
};
const MAP: [u16; 4] = [1, 0, 1, 2];

#[test]
fn shares_and_reorders_without_identifying_a_pulse_as_a_state() {
    let (p, q) = (choice(3), choice(7));
    let rows = [cells(3), cells(7)];
    let ok = check(&[&p, &q], SOURCE, TARGET, &rows, &MAP).unwrap();
    assert_eq!(ok.scratch(), 16);
    assert_eq!(ok.graph().outputs, TARGET.outputs);
    assert_eq!(ok.rows(), &rows);
    // Each alteration keeps the input policy set fixed.
    for i in 0..4 {
        for k in 0..=3 {
            let mut map = MAP;
            map[i] = k;
            assert_eq!(
                check(&[&p, &q], SOURCE, TARGET, &rows, &map).is_ok(),
                map == MAP
            );
        }
    }
    for j in 0..PLAN.len() {
        for wire in (0..=16).chain([u16::MAX]) {
            for field in 0..3 {
                let mut calls = PLAN;
                let t = &mut calls[j];
                match field {
                    0 => t.seed = wire,
                    1 => t.input = wire,
                    _ => t.gate = wire,
                }
                let bad = Graph {
                    calls: &calls,
                    ..TARGET
                };
                assert_eq!(
                    check(&[&p, &q], SOURCE, bad, &rows, &MAP).is_ok(),
                    calls == PLAN
                );
            }
        }
    }
    for pin in 0..4 {
        for wire in 0..=16 {
            let mut out = [14, 11, 15, 15];
            out[pin] = wire;
            let bad = Graph {
                outputs: &out,
                ..TARGET
            };
            assert_eq!(
                check(&[&p, &q], SOURCE, bad, &rows, &MAP).is_ok(),
                out == TARGET.outputs
            );
        }
    }
}

#[test]
fn both_graphs_must_be_stratified_and_all_cells_must_match() {
    let (p, q) = (choice(3), choice(7));
    let mut rows = [cells(3), cells(7)];
    for i in 0..2 {
        for k in 0..CELLS {
            rows[i][k] ^= 64;
            assert_eq!(
                check(&[&p, &q], SOURCE, TARGET, &rows, &MAP).unwrap_err(),
                Error::Data(i)
            );
            rows[i][k] ^= 64;
        }
    }
    for node in [
        Node { input: 10, ..A },
        Node { seed: 0, ..A },
        Node {
            seed: u16::MAX,
            ..A
        },
        Node { gate: 2, ..A },
    ] {
        let mut calls = CALLS;
        calls[0] = node;
        assert_eq!(
            check(
                &[&p, &q],
                Graph {
                    calls: &calls,
                    ..SOURCE
                },
                TARGET,
                &rows,
                &MAP
            )
            .unwrap_err(),
            Error::Reference(0)
        );
    }
    let bad = Graph {
        outputs: &[0, 13, 17, 17],
        ..SOURCE
    };
    assert_eq!(
        check(&[&p, &q], bad, TARGET, &rows, &MAP).unwrap_err(),
        Error::Output(0)
    );
    assert_eq!(
        check(&[&q, &p], SOURCE, TARGET, &rows, &MAP).unwrap_err(),
        Error::Data(0)
    );
    assert_eq!(
        check(&[&p, b"FT01\x06"], SOURCE, TARGET, &rows, &MAP).unwrap_err(),
        Error::Policy(1)
    );
    assert_eq!(
        check(&[&p, &q], SOURCE, TARGET, &rows, &MAP[..3]).unwrap_err(),
        Error::Bounds
    );
}

#[test]
fn no_truncation_at_either_bound() {
    let p = choice(3);
    let rows = [cells(3)];
    let calls = vec![A; MAX_NODES + 1];
    let outputs = vec![9; MAX_REGISTERS];
    let g = Graph {
        calls: &calls[..MAX_NODES],
        registers: MAX_REGISTERS,
        outputs: &outputs,
    };
    let ids = (0..MAX_NODES as u16).collect::<Vec<_>>();
    assert_eq!(
        check(&[&p], g, g, &rows, &ids).unwrap().scratch(),
        9 + MAX_REGISTERS + 2 * MAX_NODES
    );
    for over in [
        Graph {
            registers: usize::MAX,
            ..g
        },
        Graph { calls: &calls, ..g },
        Graph { outputs: &[], ..g },
    ] {
        assert_eq!(
            check(&[&p], over, over, &rows, &ids).unwrap_err(),
            Error::Bounds
        );
    }
}
