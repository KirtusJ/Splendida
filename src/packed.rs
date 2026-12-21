//! Verification of a read-only table matched to a fixed four-argument fold.
//! The policy must come from the receiver. Literal bytes are never executed.
//!
//! ```compile_fail,E0308
//! use splendida::packed::{Checked, Proposal};
//! fn accept(_: Checked<'_>) {}
//! fn install(p: Proposal) {accept(p);}
//! ```

use crate::fold::{Abi, Table, Transition};
pub const MAX_POLICY: usize = 5 + 8 * 3 * 256;
pub const MAX_IMAGE: usize = 66;
/// Largest table loop with a load fence at the branch target.
pub const MAX_FENCED: usize = MAX_IMAGE + 3;
pub const MAX_DATA: usize = 2048;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Layout {
    P32,
    P64,
}

impl Layout {
    pub const fn bytes(self) -> usize {
        match self {
            Self::P32 => 1024,
            Self::P64 => 2048,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Layout,
    Code,
    Policy,
    TooManyStates,
    Reserved {
        byte: u8,
        state: u8,
    },
    Unused {
        byte: u8,
        state: u8,
    },
    Mismatch {
        byte: u8,
        state: u8,
        actual: Transition,
        expected: Transition,
    },
}

/// Generated data are untrusted, including when made by this library.
#[derive(Debug)]
pub struct Proposal {
    layout: Layout,
    data: [u8; MAX_DATA],
}

impl Proposal {
    pub fn as_bytes(&self) -> &[u8] {
        &self.data[..self.layout.bytes()]
    }
}

/// Attests the three borrowed byte sequences under a specific dispatch.
/// There is no public constructor and no link or load operation.
#[derive(Debug, Clone, Copy)]
pub struct Checked<'a, const FENCED: bool = false> {
    abi: Abi,
    layout: Layout,
    policy: &'a [u8],
    image: &'a [u8],
    data: &'a [u8],
}

/// A distinct receipt for the load-fenced code shape.
/// ```compile_fail,E0308
/// use splendida::packed::{Checked,Fenced};
/// fn gated(_:Fenced<'_>) {}
/// fn misuse(x:Checked<'_>){gated(x)}
/// ```
pub type Fenced<'a> = Checked<'a, true>;

impl<'a, const FENCED: bool> Checked<'a, FENCED> {
    pub fn abi(&self) -> Abi {
        self.abi
    }
    pub fn layout(&self) -> Layout {
        self.layout
    }
    pub fn policy(&self) -> &'a [u8] {
        self.policy
    }
    pub fn image(&self) -> &'a [u8] {
        self.image
    }
    pub fn data(&self) -> &'a [u8] {
        self.data
    }
    pub fn accepts(&self, seed: u8) -> bool {
        seed <= self.policy[4]
    }
}

fn parse(raw: &[u8]) -> Result<Table<'_>, Error> {
    if raw.get(4).is_some_and(|k| *k >= 8) && raw.starts_with(b"FT01") {
        return Err(Error::TooManyStates);
    }
    Table::parse(raw).map_err(|_| Error::Policy)
}

/// Render transition rows into bytes. No code emission or assembler.
/// For smaller policies each unused entry has the unique spelling zero.
pub fn derive(layout: Layout, policy: &[u8]) -> Result<Proposal, Error> {
    let t = parse(policy)?;
    let mut result = Proposal {
        layout,
        data: [0; MAX_DATA],
    };
    for q in 0..t.states() {
        let row = t.row(q as u8).ok_or(Error::Policy)?;
        for (b, e) in row.iter().enumerate() {
            let v = e.next | (u8::from(e.event) << 3);
            match layout {
                Layout::P32 => result.data[4 * b + q / 2] |= v << ((q % 2) * 4),
                Layout::P64 => result.data[8 * b + q] = v << 3,
            }
        }
    }
    Ok(result)
}

// Recognize the dispatch by structural slices. Relative branches must
// target the common return and the first load, respectively.
fn recognizes(layout: Layout, abi: Abi, code: &[u8], fence: bool) -> bool {
    let entry: &[u8] = match abi {
        Abi::SystemV => b"\x49\x89\xcb\x49\x89\xf9\x0f\xb6\xca\x89\xf2",
        Abi::Windows => b"\x4d\x89\xcb\x49\x89\xc9\x41\x0f\xb6\xc8",
    };
    let Some([0x31, 0xc0, 0x85, 0xd2, 0x74, fwd, rest @ ..]) = code.strip_prefix(entry) else {
        return false;
    };
    let Some(body) = rest.strip_suffix(b"\x48\xc1\xe1\x20\x48\x09\xc8\xc3") else {
        return false;
    };
    if body.len() != usize::from(*fwd) {
        return false;
    }
    let [0xc1, 0xe1, scale, middle @ .., back, a, b, c, 0x83, 0xe1, 7] = body else {
        return false;
    };
    if usize::from(back.wrapping_neg()) != middle.len() + 1 {
        return false;
    }
    // The displacement above must lead to the fence itself. A fence
    // at entry only would not cover a continuation through the back edge.
    let middle = if fence {
        let Some(rest) = middle.strip_prefix(&[15, 174, 232]) else {
            return false;
        };
        rest
    } else {
        middle
    };
    let Some(words) = middle.strip_prefix(b"\x45\x0f\xb6\x01") else {
        return false;
    };
    let Some(kernel) = words.strip_suffix(b"\x83\xd0\0\x49\xff\xc1\xff\xca\x75") else {
        return false;
    };
    match layout {
        Layout::P32 => {
            [*scale, *a, *b, *c] == [2, 0x44, 0x89, 0xc1]
                && kernel
                    == [
                        0x47, 0x8b, 0x04, 0x83, 0x41, 0xd3, 0xe8, 0x44, 0x89, 0xc1, 0xc1, 0xe1, 2,
                        0x41, 0x0f, 0xba, 0xe0, 3,
                    ]
        }
        Layout::P64 => {
            [*scale, *a, *b, *c] == [3, 0xc1, 0xe9, 3]
                && kernel
                    == [
                        0x4f, 0x8b, 0x04, 0xc3, 0x49, 0xd3, 0xe8, 0x44, 0x89, 0xc1, 0x41, 0x0f,
                        0xba, 0xe0, 6,
                    ]
        }
    }
}

pub(crate) fn agrees(layout: Layout, policy: &[u8], data: &[u8]) -> Result<(), Error> {
    let table = parse(policy)?;
    if data.len() != layout.bytes() {
        return Err(Error::Layout);
    }
    for byte in 0..=255u8 {
        let i = usize::from(byte);
        let row = match layout {
            Layout::P32 => u64::from(u32::from_le_bytes(
                data[4 * i..4 * i + 4]
                    .try_into()
                    .map_err(|_| Error::Layout)?,
            )),
            Layout::P64 => u64::from_le_bytes(
                data[8 * i..8 * i + 8]
                    .try_into()
                    .map_err(|_| Error::Layout)?,
            ),
        };
        for state in 0..8u8 {
            let v = match layout {
                Layout::P32 => ((row >> (4 * state)) & 15) as u8,
                Layout::P64 => {
                    let field = (row >> (8 * state)) as u8;
                    if field & 0x87 != 0 {
                        return Err(Error::Reserved { byte, state });
                    }
                    field >> 3
                }
            };
            if usize::from(state) >= table.states() {
                if v != 0 {
                    return Err(Error::Unused { byte, state });
                }
                continue;
            }
            let actual = Transition {
                next: v & 7,
                event: v >= 8,
            };
            let expected = table.step(state, byte).ok_or(Error::Policy)?;
            if actual != expected {
                return Err(Error::Mismatch {
                    byte,
                    state,
                    actual,
                    expected,
                });
            }
        }
    }
    Ok(())
}

/// Require LFENCE immediately before the load, including on continuation.
/// This checks a byte placement and the same architectural result. Host
/// serialization and microarchitectural isolation are separate questions.
pub fn check_fenced<'a>(
    layout: Layout,
    abi: Abi,
    policy: &'a [u8],
    image: &'a [u8],
    data: &'a [u8],
) -> Result<Fenced<'a>, Error> {
    if image.len() > MAX_FENCED || !recognizes(layout, abi, image, true) {
        return Err(Error::Code);
    }
    agrees(layout, policy, data)?;
    Ok(Checked {
        abi,
        layout,
        policy,
        image,
        data,
    })
}

/// Check code before policy before storage. Decode independently of the
/// producer, in input-byte order. Entries outside the policy are checked too.
pub fn check<'a>(
    layout: Layout,
    abi: Abi,
    policy: &'a [u8],
    image: &'a [u8],
    data: &'a [u8],
) -> Result<Checked<'a>, Error> {
    if image.len() > MAX_IMAGE || !recognizes(layout, abi, image, false) {
        return Err(Error::Code);
    }
    agrees(layout, policy, data)?;
    Ok(Checked {
        abi,
        layout,
        policy,
        image,
        data,
    })
}
