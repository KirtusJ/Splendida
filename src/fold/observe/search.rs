//! Assistance only. The checker reconstructs its own live rows from bytes.
//! Each queue entry joins previously disconnected vertices. The queue
//! simultaneously records predecessors for a concrete counterexample.
use super::{check, native, Abi, Error, Finding, Table, MAX_EVIDENCE, MAX_WORD};

#[must_use]
#[derive(Debug)]
pub struct Evidence {
    bytes: [u8; MAX_EVIDENCE],
    len: usize,
    finding: Finding,
}

impl Evidence {
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
    pub fn finding(&self) -> Finding {
        self.finding
    }
}

// Abstract indices 0..255, machine indices 256..511. The smallest
// abstract name in a live component is its canonical class number.
struct Forest {
    parent: [u16; 512],
    size: [u16; 512],
    least: [u16; 512],
}

impl Forest {
    fn new() -> Self {
        let ids = core::array::from_fn(|i| i as u16);
        Self {
            parent: ids,
            size: [1; 512],
            least: ids,
        }
    }

    fn root(&self, mut v: usize) -> usize {
        // Union by size. Every increase in depth at least doubles
        // component size, so no chain can exceed nine links.
        while usize::from(self.parent[v]) != v {
            v = usize::from(self.parent[v]);
        }
        v
    }

    fn join(&mut self, l: u8, r: u8) -> bool {
        let mut x = self.root(usize::from(l));
        let mut y = self.root(256 + usize::from(r));
        if x == y {
            return false;
        }
        if self.size[x] < self.size[y] {
            core::mem::swap(&mut x, &mut y);
        }
        self.parent[y] = x as u16;
        self.size[x] += self.size[y];
        self.least[x] = self.least[x].min(self.least[y]);
        true
    }

    fn write(&self, abi: Abi, last: u8, out: &mut [u8; MAX_EVIDENCE]) -> Result<usize, Error> {
        out[..4].copy_from_slice(b"SC01");
        out[4] = abi as u8;
        out[5] = last;
        let mut end = 8;
        for side in 0..2 {
            let start = end;
            for name in 0..=u8::MAX {
                let v = self.root(side * 256 + usize::from(name));
                if self.size[v] > 1 {
                    let c = u8::try_from(self.least[v]).map_err(|_| Error::Search)?;
                    out[end..end + 2].copy_from_slice(&[name, c]);
                    end += 2;
                }
            }
            let count = (end - start) / 2;
            out[6 + side] = u8::try_from(count.checked_sub(1).ok_or(Error::Search)?)
                .map_err(|_| Error::Search)?;
        }
        Ok(end)
    }
}

#[derive(Default, Copy, Clone)]
struct Edge {
    left: u8,
    right: u8,
    previous: u16,
    byte: u8,
}

fn witness(
    queue: &[Edge],
    mut cursor: usize,
    byte: u8,
    abi: Abi,
    out: &mut [u8; MAX_EVIDENCE],
) -> Result<usize, Error> {
    out[..4].copy_from_slice(b"SD01");
    out[4] = abi as u8;
    out[5] = byte;
    let mut end = 6;
    while cursor != 0 {
        let edge = queue.get(cursor).ok_or(Error::Search)?;
        let earlier = usize::from(edge.previous);
        if earlier >= cursor {
            return Err(Error::Search);
        }
        out[end] = edge.byte;
        end += 1;
        cursor = earlier;
    }
    out[5..end].reverse();
    Ok(end)
}

fn seek(
    abi: Abi,
    image: &[u8],
    table: &[u8],
    out: &mut [u8; MAX_EVIDENCE],
) -> Result<usize, Error> {
    let spec = Table::parse(table).map_err(|_| Error::Table)?;
    let body = native::body(abi, image).map_err(|_| Error::Code)?;
    let mut forest = Forest::new();
    forest.join(0, 0);
    let mut queue = [Edge::default(); MAX_WORD];
    let mut front = 0;
    let mut end = 1;
    while front < end {
        let edge = queue[front];
        let left = spec.row(edge.left).ok_or(Error::Table)?;
        let right = native::row(body, edge.right).map_err(|_| Error::Code)?;
        for (i, (p, q)) in left.into_iter().zip(right).enumerate() {
            if p.event != q.event {
                return witness(&queue, front, i as u8, abi, out);
            }
            if forest.join(p.next, q.next) {
                *queue.get_mut(end).ok_or(Error::Search)? = Edge {
                    left: p.next,
                    right: q.next,
                    previous: front as u16,
                    byte: i as u8,
                };
                end += 1;
            }
        }
        front += 1;
    }
    forest.write(abi, (spec.states() - 1) as u8, out)
}

/// Construct and replay either kind of evidence from the zero states.
/// No externally supplied certificate is required by this producer.
pub fn compare(abi: Abi, image: &[u8], table: &[u8]) -> Result<Evidence, Error> {
    let mut bytes = [0; MAX_EVIDENCE];
    let len = seek(abi, image, table, &mut bytes)?;
    let finding = check(abi, image, table, &bytes[..len])
        .map_err(|_| Error::Search)?
        .finding();
    Ok(Evidence {
        bytes,
        len,
        finding,
    })
}
