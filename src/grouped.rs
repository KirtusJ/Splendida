//! A bounded sequence of x86-64 byte transitions. Decode structure and
//! targets without the producer. Policy agreement uses the same P64 rule.
//! An accepted claim does not grant permission to use BMI2.
//!
//! ```compile_fail,E0308
//! use splendida::{packed,grouped};
//! fn consume(_: grouped::Checked<'_>){}
//! fn interchange(p: packed::Checked<'_>){ consume(p) }
//! ```
use crate::{
    fold::Abi,
    packed::{self, Error, Layout},
};

pub const MAX_IMAGE: usize = 228;
pub const MAX_FENCED: usize = MAX_IMAGE + 6;

/// A forward-only reader over the file. Branches must resolve to the exact
/// cursor boundary found by decoding, not an offset inferred from a prefix.
struct Reader<'a> {
    image: &'a [u8],
    at: usize,
}
impl Reader<'_> {
    fn take(&mut self, expected: &[u8]) -> Option<()> {
        let tail = self.image.get(self.at..)?;
        if !tail.starts_with(expected) {
            return None;
        }
        self.at += expected.len();
        Some(())
    }
    fn branch(&mut self, op: &[u8], long: bool) -> Option<usize> {
        self.take(op)?;
        let rel = if long {
            let w = self.image.get(self.at..self.at + 4)?;
            self.at += 4;
            i32::from_le_bytes(w.try_into().ok()?)
        } else {
            let b = *self.image.get(self.at)?;
            self.at += 1;
            i32::from(b as i8)
        };
        usize::try_from(i64::try_from(self.at).ok()? + i64::from(rel)).ok()
    }
    fn transition(&mut self, j: u8) -> Option<()> {
        self.take(&[0x45, 15, 182, 65, j])?;
        self.take(&[196, 130, 243, 247, 12, 195])?;
        self.take(&[15, 186, 225, 6])?;
        self.take(&[131, 208, 0])
    }
}

fn read_loop(abi: Abi, k: u8, image: &[u8], fence: bool) -> Option<()> {
    if !(2..=8).contains(&k) || image.len() > (if fence { MAX_FENCED } else { MAX_IMAGE }) {
        return None;
    }
    let mut r = Reader { image, at: 0 };
    match abi {
        Abi::Windows => r.take(&[77, 137, 203, 73, 137, 201, 65, 15, 182, 200])?,
        Abi::SystemV => r.take(&[73, 137, 203, 73, 137, 249, 15, 182, 202, 137, 242])?,
    }
    r.take(&[49, 192, 193, 225, 3])?;
    r.take(&[131, 250, k])?;
    let residue = r.branch(&[15, 130], true)?;
    let head = r.at;
    if fence {
        r.take(&[15, 174, 232])?;
    }
    for j in 0..k {
        r.transition(j)?;
    }
    r.take(&[73, 131, 193, k])?;
    r.take(&[131, 234, k])?;
    r.take(&[131, 250, k])?;
    if r.branch(&[15, 131], true)? != head || residue != r.at {
        return None;
    }
    r.take(&[133, 210])?;
    let finish = r.branch(&[116], false)?;
    let tail = r.at;
    if fence {
        r.take(&[15, 174, 232])?;
    }
    r.transition(0)?;
    r.take(&[73, 255, 193, 255, 202])?;
    if r.branch(&[117], false)? != tail || finish != r.at {
        return None;
    }
    r.take(&[193, 233, 3, 131, 225, 7])?;
    r.take(&[72, 193, 225, 32, 72, 9, 200, 195])?;
    (r.at == image.len()).then_some(())
}

#[derive(Clone, Copy, Debug)]
pub struct Checked<'a, const FENCED: bool = false> {
    abi: Abi,
    steps: u8,
    policy: &'a [u8],
    image: &'a [u8],
    data: &'a [u8],
}

/// A distinct receipt for the load-fenced code shape.
/// ```compile_fail,E0308
/// use splendida::grouped::{Checked,Fenced};
/// fn gated(_:Fenced<'_>) {}
/// fn misuse(x:Checked<'_>){gated(x)}
/// ```
pub type Fenced<'a> = Checked<'a, true>;

impl<'a, const FENCED: bool> Checked<'a, FENCED> {
    pub fn abi(&self) -> Abi {
        self.abi
    }
    pub fn steps(&self) -> u8 {
        self.steps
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

/// Move the policy/data facts to a newly checked schedule. ABI, policy
/// and data come only from the old evidence. CPU availability is separate.
pub fn transfer<'a>(
    prior: packed::Checked<'a>,
    k: u8,
    image: &'a [u8],
) -> Result<Checked<'a>, Error> {
    if prior.layout() != Layout::P64 {
        return Err(Error::Layout);
    }
    read_loop(prior.abi(), k, image, false).ok_or(Error::Code)?;
    Ok(Checked {
        abi: prior.abi(),
        steps: k,
        policy: prior.policy(),
        image,
        data: prior.data(),
    })
}

/// Check both barrier targets afresh. Only table facts cross from a prior claim.
pub fn transfer_fenced<'a>(
    prior: packed::Fenced<'a>,
    k: u8,
    image: &'a [u8],
) -> Result<Fenced<'a>, Error> {
    if prior.layout() != Layout::P64 {
        return Err(Error::Layout);
    }
    read_loop(prior.abi(), k, image, true).ok_or(Error::Code)?;
    Ok(Checked {
        abi: prior.abi(),
        steps: k,
        policy: prior.policy(),
        image,
        data: prior.data(),
    })
}

/// Require a load fence for every block and every residual byte. This is
/// a structural condition, with no CPU or side-channel guarantee.
pub fn check_fenced<'a>(
    abi: Abi,
    k: u8,
    policy: &'a [u8],
    image: &'a [u8],
    data: &'a [u8],
) -> Result<Fenced<'a>, Error> {
    read_loop(abi, k, image, true).ok_or(Error::Code)?;
    packed::agrees(Layout::P64, policy, data)?;
    Ok(Checked {
        abi,
        steps: k,
        policy,
        image,
        data,
    })
}

/// The expected block size and ABI are receiver inputs, never inferred.
pub fn check<'a>(
    abi: Abi,
    k: u8,
    policy: &'a [u8],
    image: &'a [u8],
    data: &'a [u8],
) -> Result<Checked<'a>, Error> {
    read_loop(abi, k, image, false).ok_or(Error::Code)?;
    packed::agrees(Layout::P64, policy, data)?;
    Ok(Checked {
        abi,
        steps: k,
        policy,
        image,
        data,
    })
}
