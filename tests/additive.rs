use splendida::fold::{
    additive::{check, Error},
    Table,
};

fn policy(n: u16, w: impl Fn(u16) -> u16) -> Vec<u8> {
    let mut v = b"FT01".to_vec();
    v.push((n - 1) as u8);
    for i in 0..n {
        let mut last = None;
        for x in 0..256 {
            let value = i + w(x);
            let entry = ((value % n) as u8, u8::from(value >= n));
            if last == Some(entry) {
                let end = v.len() - 3;
                v[end] = x as u8;
            } else {
                v.extend([x as u8, entry.0, entry.1]);
                last = Some(entry);
            }
        }
    }
    v
}

#[test]
fn one_to_256_states_including_full_radix() {
    for n in 1..=256u16 {
        let w = |x: u16| if x == 255 { n } else { (x + 1) % (n + 1) };
        let data = policy(n, w);
        let table = Table::parse(&data).unwrap();
        let evidence = check(&table).unwrap();
        assert!(std::ptr::eq(evidence.policy(), &table));
        for x in 0..256 {
            assert_eq!(evidence.weights()[x as usize], w(x));
        }
    }
}

#[test]
fn a_silent_wrong_successor_or_wrong_event_has_a_witness() {
    let d = policy(8, |x| if x == 255 { 1 } else { 0 });
    let t = Table::parse(&d).unwrap();
    assert_eq!(check(&t).unwrap().weights()[255], 1);
    for (slot, actual) in [(1, 0), (2, 9)] {
        let mut bad = d.clone();
        let at = bad.len() - slot;
        bad[at] ^= 1;
        let t = Table::parse(&bad).unwrap();
        assert_eq!(
            check(&t).unwrap_err(),
            Error::Mismatch {
                state: 7,
                byte: 255,
                required: 8,
                actual
            }
        );
    }
}

#[test]
fn zero_state_event_cannot_be_assumed_silent() {
    let data = policy(256, |_| 256);
    let t = Table::parse(&data).unwrap();
    assert_eq!(check(&t).unwrap().weights(), &[256; 256]);
    let mut bad = data;
    bad[6] = 255;
    let t = Table::parse(&bad).unwrap();
    assert_eq!(
        check(&t).unwrap_err(),
        Error::Mismatch {
            state: 1,
            byte: 0,
            required: 512,
            actual: 257
        }
    );
}
