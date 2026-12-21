use super::{Error, Transition};

/// A validated, canonical run-length table supplied by the receiver.
#[derive(Debug)]
pub struct Table<'a> {
    data: &'a [u8],
    states: usize,
    offsets: [usize; 257],
}

impl<'a> Table<'a> {
    pub fn parse(data: &'a [u8]) -> Result<Self, Error> {
        let [b'F', b'T', b'0', b'1', last, ..] = data else {
            return Err(Error::Table);
        };
        let states = usize::from(*last) + 1;
        if data.len() > 5 + 3 * 256 * states {
            return Err(Error::Table);
        }
        let mut offsets = [0; 257];
        let mut position = 5;
        for slot in &mut offsets[..states] {
            *slot = position;
            let mut end = 0;
            let mut previous = None;
            while end < 256 {
                let [through, next, event, ..] = &data[position..] else {
                    return Err(Error::Table);
                };
                if usize::from(*through) < end
                    || next > last
                    || *event > 1
                    || previous == Some((*next, *event))
                {
                    return Err(Error::Table);
                }
                end = usize::from(*through) + 1;
                previous = Some((*next, *event));
                position += 3;
            }
        }
        if position != data.len() {
            return Err(Error::Table);
        }
        offsets[states] = position;
        Ok(Self {
            data,
            states,
            offsets,
        })
    }

    pub fn states(&self) -> usize {
        self.states
    }

    /// Look up one transition without expanding a row. At most 256 runs
    /// are searched. The last inclusive endpoint is always 255.
    pub fn step(&self, state: u8, byte: u8) -> Option<Transition> {
        let n = usize::from(state);
        if n >= self.states {
            return None;
        }
        let runs = self.data[self.offsets[n]..self.offsets[n + 1]]
            .as_chunks::<3>()
            .0;
        let i = runs.partition_point(|r| r[0] < byte);
        let [_, next, event] = *runs.get(i)?;
        Some(Transition {
            next,
            event: event == 1,
        })
    }

    pub fn row(&self, state: u8) -> Option<[Transition; 256]> {
        let n = usize::from(state);
        if n >= self.states {
            return None;
        }
        let mut out = [Transition {
            next: 0,
            event: false,
        }; 256];
        let mut first = 0;
        for run in self.data[self.offsets[n]..self.offsets[n + 1]]
            .as_chunks::<3>()
            .0
        {
            let through = usize::from(run[0]);
            out[first..=through].fill(Transition {
                next: run[1],
                event: run[2] == 1,
            });
            first = through + 1;
        }
        Some(out)
    }
}
