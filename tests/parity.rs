use splendida::fold::{
    parity::{Error, Rule},
    Table,
};

fn policy([t, m, e]: [u8; 3], mutate: Option<(u8, u8)>) -> Vec<u8> {
    let mut out = b"FT01\x02".to_vec();
    for s in 0..3 {
        let mut previous = None;
        for x in 0..=255 {
            let next = if s == 2 {
                1
            } else if x == t {
                s ^ 1
            } else if s == 1 && x == e {
                2
            } else {
                s
            };
            let event = u8::from((s == 0 && x == m) ^ (mutate == Some((s, x))));
            if previous == Some((next, event)) {
                let n = out.len();
                out[n - 3] = x;
            } else {
                out.extend([x, next, event]);
                previous = Some((next, event));
            }
        }
    }
    out
}

#[test]
fn entire_policy_required() {
    let roles = [34, 58, 92];
    for s in 0..=2 {
        for b in 0..=255 {
            let p = policy(roles, Some((s, b)));
            assert_eq!(
                Rule::bind(&p, 34, 58, 92).unwrap_err(),
                Error::Transition { state: s, byte: b }
            );
        }
    }
    let mut p = policy(roles, None);
    assert!(matches!(Rule::bind(&p, 34, 34, 92), Err(Error::Roles)));
    assert!(matches!(
        Rule::bind(&p, 58, 34, 92),
        Err(Error::Transition { .. })
    ));
    assert_eq!(
        Rule::bind(&p, 34, 58, 92).unwrap().run(3, b""),
        Err(Error::Seed)
    );
    p.pop();
    assert!(matches!(Rule::bind(&p, 34, 58, 92), Err(Error::Policy)));
}

#[test]
fn compare_every_prefix_and_seed() {
    for roles in [
        [34, 58, 92],
        [0, 128, 255],
        [255, 1, 0],
        [39, 44, 92],
        [127, 128, 1],
    ] {
        let [q, c, e] = roles;
        let bytes = policy(roles, None);
        let rule = Rule::bind(&bytes, q, c, e).unwrap();
        let reference = Table::parse(&bytes).unwrap();
        let mut data = [0u8; 259];
        let mut g = 0x12345u32;
        for density in 0..=8 {
            for b in data.iter_mut() {
                g = g.wrapping_mul(1664525).wrapping_add(1013904223);
                *b = if g >> 29 < density {
                    roles[g as usize % 3]
                } else {
                    (g >> 8) as u8
                };
            }
            for seed in 0..=2 {
                let mut expected = (seed, 0);
                assert_eq!(rule.run(seed, &[]), Ok(expected));
                for (n, &b) in data.iter().enumerate() {
                    let step = reference.step(expected.0, b).unwrap();
                    expected = (step.next, expected.1 + usize::from(step.event));
                    assert_eq!(rule.run(seed, &data[..=n]), Ok(expected));
                }
            }
        }
    }
}

#[test]
fn joined_masks_and_escape_debt() {
    let bytes = policy([34, 58, 92], None);
    let r = Rule::bind(&bytes, 34, 58, 92).unwrap();
    let mut line = [b'x'; 128];
    line[31] = 34;
    line[32] = 58;
    assert_eq!(r.run(0, &line), Ok((1, 0)));
    line[63] = 92;
    line[64] = 34;
    line[65] = 58;
    assert_eq!(r.run(0, &line), Ok((1, 0)));
    assert_eq!(r.run(0, &line[..64]), Ok((2, 0)));
    assert_eq!(r.run(2, &line[64..]), Ok((1, 0)));
    assert_eq!(r.run(2, &[]), Ok((2, 0)));
    for i in 0..=128 {
        for s in 0..=2 {
            let (q, x) = r.run(s, &line[..i]).unwrap();
            let (p, y) = r.run(q, &line[i..]).unwrap();
            assert_eq!(r.run(s, &line), Ok((p, x + y)));
        }
    }
}
