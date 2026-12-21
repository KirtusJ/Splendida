//! Desktop proposer for a same-byte cascade and an independent check mode.
#![forbid(unsafe_code)]
use splendida::{
    cascade::{self, Error, Inputs, MAX_PAIRS, MAX_PROOF},
    fold::{Table, Transition, MAX_TABLE},
};
use std::{
    collections::BTreeMap,
    env,
    ffi::OsStr,
    fs::File,
    io::{self, IsTerminal, Read, Write},
    process::ExitCode,
};

fn read(src: impl Read, cap: usize) -> io::Result<Vec<u8>> {
    let mut buf = Vec::new();
    src.take((cap + 1) as u64).read_to_end(&mut buf)?;
    Ok(buf)
}
fn source(path: &OsStr) -> io::Result<Vec<u8>> {
    let f = File::open(path)?;
    if !f.metadata()?.is_file() {
        return Err(io::Error::other("expected regular file"));
    }
    read(f, MAX_TABLE)
}

// The search may allocate. Its proposed result must pass the public checker.
// Compute one row for every pair, including rows unreachable from (0,0).
fn derive(s: Inputs<'_>) -> Result<(Vec<u8>, Vec<u8>), Error> {
    let a = Table::parse(s.left).map_err(|_| Error::Table)?;
    let b = Table::parse(s.clear).map_err(|_| Error::Table)?;
    let c = Table::parse(s.raised).map_err(|_| Error::Table)?;
    let (m, n) = (a.states(), b.states());
    if n != c.states() {
        return Err(Error::Modes);
    }
    let size = m
        .checked_mul(n)
        .filter(|&k| k <= MAX_PAIRS)
        .ok_or(Error::Capacity)?;
    let mut product = Vec::with_capacity(size);
    for i in 0..m {
        let left = a.row(i as u8).ok_or(Error::Table)?;
        for j in 0..n {
            let zero = b.row(j as u8).ok_or(Error::Table)?;
            let one = c.row(j as u8).ok_or(Error::Table)?;
            product.push(core::array::from_fn::<_, 256, _>(|x| {
                let r = if left[x].event { one[x] } else { zero[x] };
                let next = usize::from(left[x].next) * n + usize::from(r.next);
                Transition {
                    next: next as u8,
                    event: r.event,
                }
            }));
        }
    }
    // Include the old label in each signature. A strict change always
    // increases the number of classes. Labels follow first occurrence.
    let mut labels = vec![0; size];
    let mut answer = None;
    for _ in 0..size {
        let mut groups = BTreeMap::new();
        let mut reps = Vec::new();
        let mut new = Vec::with_capacity(size);
        for (i, row) in product.iter().enumerate() {
            let mut key = [0u8; 513];
            key[0] = labels[i];
            for (k, t) in row.iter().enumerate() {
                key[1 + 2 * k] = labels[t.next as usize];
                key[2 + 2 * k] = t.event as u8;
            }
            let g = groups.entry(key).or_insert_with(|| {
                let label = reps.len() as u8;
                reps.push(i);
                label
            });
            new.push(*g)
        }
        if new == labels {
            answer = Some(reps);
            break;
        }
        labels = new;
    }
    let reps = answer.ok_or(Error::Capacity)?;
    let last = (reps.len() - 1) as u8;
    let mut table = b"FT01".to_vec();
    table.push(last);
    for i in reps {
        let image = product[i].map(|t| (labels[t.next as usize], t.event as u8));
        for (x, &(state, event)) in image.iter().enumerate() {
            if x == 255 || image[x + 1] != (state, event) {
                table.extend_from_slice(&[x as u8, state, event]);
            }
        }
    }
    let mut cert = b"FC01".to_vec();
    cert.extend_from_slice(&[(m - 1) as u8, (n - 1) as u8, last]);
    cert.extend_from_slice(&labels);
    cascade::check(s, &table, &cert)?;
    Ok((table, cert))
}

fn run() -> io::Result<u8> {
    let mut it = env::args_os().skip(1);
    let (Some(action), Some(a), Some(b), Some(c)) = (it.next(), it.next(), it.next(), it.next())
    else {
        return Ok(3);
    };
    let target = it.next();
    if it.next().is_some()
        || match action.to_str() {
            Some("table" | "prove") => target.is_some() || io::stdout().is_terminal(),
            Some("check") => target.is_none() || io::stdin().is_terminal(),
            _ => true,
        }
    {
        return Ok(3);
    }
    let left = source(&a)?;
    let clear = source(&b)?;
    let raised = source(&c)?;
    let input = Inputs {
        left: &left,
        clear: &clear,
        raised: &raised,
    };
    let result = if let Some(path) = target {
        let table = source(&path)?;
        let proposal = read(io::stdin().lock(), MAX_PROOF)?;
        cascade::check(input, &table, &proposal).map(|_| None)
    } else {
        derive(input).map(|(policy, cert)| Some(if action == "table" { policy } else { cert }))
    };
    match result {
        Ok(Some(data)) => {
            let mut out = io::stdout().lock();
            out.write_all(&data)?;
            out.flush()?;
            Ok(0)
        }
        Ok(None) => Ok(0),
        Err(err) => {
            writeln!(io::stderr().lock(), "FC01\t{err:?}")?;
            Ok(
                if matches!(
                    err,
                    Error::Disagreement { .. } | Error::Uncovered(_) | Error::Initial
                ) {
                    1
                } else {
                    2
                },
            )
        }
    }
}
fn main() -> ExitCode {
    match run() {
        Ok(n) => ExitCode::from(n),
        Err(e) => {
            let _ = writeln!(io::stderr().lock(), "FC01\t{e}");
            ExitCode::from(3)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Binary alphabet with raw byte classes 0..127 and 128..255.
    // Each two-bit field encodes a successor in its high bit and output
    // in its low bit. Compare with an independent interpreter of those bits.
    fn trans(bits: u8, state: u8, x: u8) -> (u8, u8) {
        let field = (bits >> (4 * state + 2 * x)) & 3;
        (field >> 1, field & 1)
    }
    fn raw(bits: u8) -> Vec<u8> {
        let mut v = b"FT01\x01".to_vec();
        for i in 0..=1 {
            let a = trans(bits, i, 0);
            let b = trans(bits, i, 1);
            if a != b {
                v.extend([127, a.0, a.1])
            }
            v.extend([255, b.0, b.1])
        }
        v
    }
    fn signature(m: [u8; 3], s: u8) -> u64 {
        // Equal output traces on all 4-step words include all shorter
        // prefixes. At most 3 strict partition refinements are possible.
        let mut sig = 0;
        for word in 0u8..16 {
            let (mut i, mut j) = (s / 2, s % 2);
            for k in 0..4 {
                let x = (word >> k) & 1;
                let (l, event) = trans(m[0], i, x);
                let (r, v) = trans(m[1 + usize::from(event)], j, x);
                sig = (sig << 1) | u64::from(v);
                (i, j) = (l, r);
            }
        }
        sig
    }

    fn compare(m: [u8; 3]) {
        let [a, b, c] = m.map(raw);
        let (t, w) = derive(Inputs {
            left: &a,
            clear: &b,
            raised: &c,
        })
        .unwrap();
        let v = [0, 1, 2, 3].map(|i| signature(m, i));
        for i in 0..4 {
            for j in 0..4 {
                assert_eq!(v[i] == v[j], w[7 + i] == w[7 + j], "{m:?}");
            }
        }
        assert_eq!(w[6], t[4]);
    }

    #[test]
    fn four_state_classes() {
        let unary = |n: u16| {
            let v = (n & 15) as u8;
            (v & 3) * 5 + (v >> 2) * 80
        };
        for n in 0u16..4096 {
            compare([unary(n), unary(n >> 4), unary(n >> 8)]);
        }
        let mut s = 0x4b27u32;
        for _ in 0..512 {
            s = s.wrapping_mul(1664525).wrapping_add(1013904223);
            let [a, b, c, _] = s.to_le_bytes();
            compare([a, b, c]);
        }
    }
}
