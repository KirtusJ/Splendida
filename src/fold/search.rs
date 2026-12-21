//! Untrusted assistance. Derive the only possible zero-anchored map on
//! reachable states. The public checker does not call this module.
use super::{check_profile, Abi, Certificate, Error, Profile, Table, Transition, MAX_CERTIFICATE};

pub fn prove(abi: Abi, image: &[u8], table: &[u8]) -> Result<Certificate, Error> {
    prove_profile(Profile::Ef01, abi, image, table)
}

pub fn prove_profile(
    profile: Profile,
    abi: Abi,
    image: &[u8],
    table: &[u8],
) -> Result<Certificate, Error> {
    let spec = Table::parse(table)?;
    let code = profile.body(abi, image)?;
    let mut queue = [0; 256];
    let (mut front, mut end) = (0, 1);
    let mut known = [None; 256];
    known[0] = Some(0);
    let mut used = [false; 256];
    used[0] = true;
    while front < end {
        let state = queue[front];
        front += 1;
        let seed = known[usize::from(state)].ok_or(Error::Certificate)?;
        let row = spec.row(state).ok_or(Error::Table)?;
        let results = profile.row(code, seed)?;
        for (i, (tr, actual)) in row.into_iter().zip(results).enumerate() {
            let byte = i as u8;
            let slot = &mut known[usize::from(tr.next)];
            if let Some(next) = *slot {
                let expected = Transition {
                    next,
                    event: tr.event,
                };
                if actual != expected {
                    return Err(Error::Step {
                        state,
                        byte,
                        expected,
                        actual,
                    });
                }
            } else {
                if actual.event != tr.event {
                    return Err(Error::Event {
                        state,
                        byte,
                        expected: tr.event,
                        actual: actual.event,
                    });
                }
                if core::mem::replace(&mut used[usize::from(actual.next)], true) {
                    return Err(Error::Collision {
                        state,
                        byte,
                        next: tr.next,
                        representative: actual.next,
                    });
                }
                *slot = Some(actual.next);
                // A state enters the queue once, at its first assignment.
                queue[end] = tr.next;
                end += 1;
            }
        }
    }
    let mut bytes = [0; MAX_CERTIFICATE];
    bytes[..4].copy_from_slice(b"SF01");
    bytes[4] = abi as u8;
    bytes[5] = (spec.states() - 1) as u8;
    for i in 0..spec.states() {
        bytes[6 + i] = known[i].ok_or(Error::Unreached(i as u8))?;
    }
    let result = Certificate {
        bytes,
        len: 6 + spec.states(),
    };
    check_profile(profile, abi, image, table, result.as_bytes())?;
    Ok(result)
}
