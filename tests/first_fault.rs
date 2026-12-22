use splendida::fold::{
    first_fault::{Error, FirstFault, Outcome},
    Table,
};

// Same FT01 fixture as Splendida.FirstFault.interlock.
const LOCK: &[u8] = &[
    70, 84, 48, 49, 4, 0, 0, 0, 1, 1, 0, 2, 2, 0, 255, 4, 1, 0, 1, 0, 1, 4, 1, 2, 3, 0, 3, 0, 0,
    255, 4, 1, 0, 2, 0, 1, 3, 0, 2, 4, 1, 3, 0, 0, 255, 4, 1, 0, 3, 0, 2, 4, 1, 3, 0, 0, 255, 4, 1,
    255, 4, 0,
];

#[test]
fn interlock() {
    let check = FirstFault::check(LOCK, 4).unwrap();
    let table = Table::parse(LOCK).unwrap();
    assert_eq!(check.scan(5, &[]), Err(Error::State));
    assert_eq!(check.scan(4, &[255; 500]), Ok(Outcome::Already));
    assert_eq!(
        check.scan(0, &[1, 2, 3, 0, 1, 1, 3]),
        Ok(Outcome::Entered(5))
    );
    assert_eq!(check.scan(0, &[1, 2]), Ok(Outcome::Clear(3)));
    for initial in 0..5 {
        // Include an actual high invalid byte. Replay full suffixes even
        // after a fault, to challenge the optimizing path independently.
        for mut i in 0..5usize.pow(6) {
            let data: [u8; 6] = core::array::from_fn(|_| {
                let b = [0, 1, 2, 3, 255][i % 5];
                i /= 5;
                b
            });
            let mut q = initial;
            let mut events = Vec::new();
            for (at, &b) in data.iter().enumerate() {
                let step = table.step(q, b).unwrap();
                if step.event {
                    events.push(at)
                }
                q = step.next;
            }
            match check.scan(initial, &data).unwrap() {
                Outcome::Already => assert!(initial == 4 && q == 4 && events.is_empty()),
                Outcome::Clear(state) => assert!(state != 4 && state == q && events.is_empty()),
                Outcome::Entered(at) => assert!(initial != 4 && q == 4 && events == [at]),
            }
        }
    }
}

#[test]
fn failures() {
    for q in 0..4 {
        assert!(matches!(
            FirstFault::check(LOCK, q),
            Err(Error::Mismatch { .. })
        ));
    }
    for i in (7..LOCK.len()).step_by(3) {
        let mut bytes = LOCK.to_vec();
        bytes[i] ^= 1;
        assert!(FirstFault::check(&bytes, 4).is_err());
    }
    // A silent escape, starting in the fault state; no event is emitted.
    let mut bytes = LOCK.to_vec();
    bytes[LOCK.len() - 2] = 0;
    assert!(matches!(
        FirstFault::check(&bytes, 4),
        Err(Error::Mismatch {
            state: 4,
            byte: 0,
            ..
        })
    ));
    assert!(matches!(
        FirstFault::check(&LOCK[..9], 4),
        Err(Error::Table)
    ));
    assert!(matches!(FirstFault::check(LOCK, 5), Err(Error::State)));
}

#[test]
fn unreachable_row_and_largest_table() {
    let mut bytes = b"FT01\xff".to_vec();
    for q in 0..=255u8 {
        bytes.extend([255, q, 0]);
    }
    let check = FirstFault::check(&bytes, 255).unwrap();
    assert_eq!(check.scan(254, &[0, 255]), Ok(Outcome::Clear(254)));
    *bytes.last_mut().unwrap() = 1;
    assert!(matches!(
        FirstFault::check(&bytes, 255),
        Err(Error::Mismatch {
            state: 255,
            byte: 0,
            ..
        })
    ));
}
