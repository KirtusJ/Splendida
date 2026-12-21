//! A bounded producer of SL01 objects. The checker does not reuse its
//! reachability masks, rows, partitions or path construction.
use super::{Certificate, Error, Table, LIMIT, MAX_EVIDENCE};

#[derive(Clone, Copy, Default)]
struct Test {
    suffix: [u8; LIMIT],
    len: usize,
    answer: [u8; LIMIT],
}
impl Test {
    fn prepend(old: Self, b: u8, v: [u8; LIMIT]) -> Self {
        let mut new = Self {
            answer: v,
            len: old.len + 1,
            ..Self::default()
        };
        new.suffix[0] = b;
        new.suffix[1..new.len].copy_from_slice(&old.suffix[..old.len]);
        new
    }
}

type Layers = [[u16; LIMIT + 1]; LIMIT + 1];

fn histories(table: &Table<'_>) -> Result<Layers, Error> {
    let mut edge = [[0u16; 2]; LIMIT];
    for (s, pair) in edge[..table.states()].iter_mut().enumerate() {
        let row = table.row(s as u8).ok_or(Error::Inconsistent)?;
        for tr in row {
            pair[usize::from(tr.event)] |= 1 << tr.next;
        }
    }
    let mut masks = [[0; LIMIT + 1]; LIMIT + 1];
    masks[0][0] = 1;
    for depth in 1..=LIMIT {
        for count in 0..depth {
            let from = masks[depth - 1][count];
            for (s, targets) in edge.iter().enumerate() {
                if from & (1 << s) != 0 {
                    masks[depth][count] |= targets[0];
                    masks[depth][count + 1] |= targets[1];
                }
            }
        }
    }
    Ok(masks)
}

fn prefix(
    t: &Table<'_>,
    masks: &Layers,
    mut state: usize,
    mut count: usize,
    raw: &mut [u8],
) -> Result<(), Error> {
    'back: for i in (0..raw.len()).rev() {
        for (n, &sources) in masks[i]
            .iter()
            .enumerate()
            .take(count + 1)
            .skip(count.saturating_sub(1))
        {
            for prev in 0..t.states() {
                if sources & (1 << prev) == 0 {
                    continue;
                }
                let row = t.row(prev as u8).ok_or(Error::Inconsistent)?;
                if let Some(x) = row
                    .iter()
                    .position(|r| usize::from(r.next) == state && n + usize::from(r.event) == count)
                {
                    raw[i] = x as u8;
                    count = n;
                    state = prev;
                    continue 'back;
                }
            }
        }
        return Err(Error::Inconsistent);
    }
    if count != 0 || state != 0 {
        return Err(Error::Inconsistent);
    }
    Ok(())
}

fn distinguish(
    t: &Table<'_>,
    tests: &[Test],
    same: &[u16; LIMIT],
    selected: u16,
    compact: bool,
) -> Result<Option<Test>, Error> {
    // Include the empty word. If a class splits, prefer a short suffix
    // that separates many still-equal pairs. No optimality is required.
    let mut chosen = None;
    let mut best = (0, 0);
    let empty = Test::default();
    for old in core::iter::once(&empty).chain(tests) {
        if old.len >= LIMIT {
            continue;
        }
        for b in 0..=255 {
            let mut output = [0; LIMIT];
            let mut score = 0;
            for x in 0..t.states() {
                let tr = t.step(x as u8, b).ok_or(Error::Inconsistent)?;
                let val = u8::from(tr.event) + old.answer[usize::from(tr.next)];
                output[x] = val;
                for (y, &earlier) in output[..x].iter().enumerate() {
                    if earlier != val
                        && same[x] & (1 << y) != 0
                        && selected & (1 << x) != 0
                        && selected & (1 << y) != 0
                    {
                        score += 1
                    }
                }
            }
            let rank = if compact {
                (score, LIMIT - old.len)
            } else {
                (LIMIT - old.len, score)
            };
            if score > 0 && rank > best {
                best = rank;
                chosen = Some(Test::prepend(*old, b, output));
            }
        }
    }
    Ok(chosen)
}

fn split(same: &mut [u16; LIMIT], v: &[u8; LIMIT]) {
    for (x, mask) in same.iter_mut().enumerate() {
        for (y, &r) in v.iter().enumerate() {
            if v[x] != r {
                *mask &= !(1 << y)
            }
        }
    }
}

fn representatives(mut mask: u16, same: &[u16; LIMIT]) -> u16 {
    let mut out = 0;
    while mask != 0 {
        let x = mask.trailing_zeros() as usize;
        out |= 1 << x;
        mask &= !same[x];
    }
    out
}

fn add(cert: &mut Certificate, test: &Test) -> Result<(), Error> {
    if cert.buf[6] >= cert.buf[4] - 1 {
        return Err(Error::Inconsistent);
    }
    cert.buf[6] += 1;
    cert.buf[cert.length] = test.len as u8;
    cert.length += 1;
    let end = cert.length + test.len;
    cert.buf[cert.length..end].copy_from_slice(&test.suffix[..test.len]);
    cert.length = end;
    Ok(())
}

/// Look for the strongest simultaneous prefix cut within 16 bytes and
/// 16 states. The returned number never claims a global upper bound.
pub fn prove(raw: &[u8]) -> Result<Certificate, Error> {
    let t = Table::parse(raw).map_err(|_| Error::Table)?;
    if t.states() > LIMIT {
        return Err(Error::SearchScope);
    }
    let masks = histories(&t)?;
    let mut tests = [Test::default(); LIMIT - 1];
    let mut same = [u16::MAX; LIMIT];
    let mut used = 0;
    while used + 1 < t.states() {
        let Some(test) = distinguish(&t, &tests[..used], &same, u16::MAX, false)? else {
            break;
        };
        split(&mut same, &test.answer);
        tests[used] = test;
        used += 1;
    }
    let mut selected = 1u16;
    let (mut width, mut events) = (0usize, 0usize);
    for (l, row) in masks.iter().enumerate() {
        for (n, &mask) in row[..=l].iter().enumerate() {
            let reps = representatives(mask, &same);
            if reps.count_ones() > selected.count_ones() {
                selected = reps;
                width = l;
                events = n;
            }
        }
    }
    let amount = selected.count_ones() as u8;
    let mut cert = Certificate {
        buf: [0; MAX_EVIDENCE],
        length: 7,
    };
    cert.buf[..7].copy_from_slice(&[b'S', b'L', b'0', b'1', amount, width as u8, 0]);
    for s in 0..t.states() {
        if selected & (1 << s) == 0 {
            continue;
        }
        let end = cert.length + width;
        prefix(&t, &masks, s, events, &mut cert.buf[cert.length..end])?;
        cert.length = end;
    }

    // A second pass can reuse longer words to separate several classes
    // at once. Retain the initial restricted set if it occupies fewer bytes.
    let mut cheap = Certificate {
        buf: cert.buf,
        length: cert.length,
    };
    let mut separated = [u16::MAX; LIMIT];
    for test in &tests[..used] {
        let before = representatives(selected, &separated);
        split(&mut separated, &test.answer);
        if representatives(selected, &separated) != before {
            add(&mut cert, test)?
        }
    }
    same.fill(u16::MAX);
    while representatives(selected, &same) != selected {
        let word =
            distinguish(&t, &tests[..used], &same, selected, true)?.ok_or(Error::Inconsistent)?;
        split(&mut same, &word.answer);
        add(&mut cheap, &word)?;
        if cheap.length >= cert.length {
            break;
        }
    }
    if cheap.length < cert.length {
        cert = cheap
    }
    super::check(raw, cert.as_bytes(), amount).map_err(|_| Error::Inconsistent)?;
    Ok(cert)
}
