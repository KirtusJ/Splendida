//! A small owned copy of the checked image and representation, with a
//! separately borrowed policy. No addresses, allocations or executable rights.
use super::{check_profile, Abi, Checked, Error, Profile, MAX_REGISTER_IMAGE};

/// Retain one complete agreement without borrowing a staging buffer.
/// This value has no public constructor from fields or wire serialization.
/// Replacing a map, grammar, ABI or policy requires a fresh check.
#[derive(Debug)]
pub struct Retained<'p> {
    table: &'p [u8],
    proof: Encoding,
}

#[derive(Debug, Clone)]
struct Encoding {
    profile: Profile,
    abi: Abi,
    bytes: [u8; MAX_REGISTER_IMAGE],
    length: usize,
    map: [u8; 256],
    states: usize,
}

impl<'p> Retained<'p> {
    /// The receiver selects the profile, ABI and policy. Recompute every
    /// state/byte pair, including unreachable states, before copying evidence.
    pub fn check(
        profile: Profile,
        abi: Abi,
        image: &[u8],
        table: &'p [u8],
        certificate: &[u8],
    ) -> Result<Self, Error> {
        let checked = check_profile(profile, abi, image, table, certificate)?;
        let length = checked.image().len();
        let states = checked.map.len();
        let mut bytes = [0; MAX_REGISTER_IMAGE];
        bytes
            .get_mut(..length)
            .ok_or(Error::Code)?
            .copy_from_slice(checked.image());
        let mut map = [0; 256];
        map.get_mut(..states)
            .ok_or(Error::Certificate)?
            .copy_from_slice(checked.map);
        Ok(Self {
            table,
            proof: Encoding {
                profile,
                abi,
                bytes,
                length,
                map,
                states,
            },
        })
    }

    pub fn table(&self) -> &'p [u8] {
        self.table
    }
    pub fn profile(&self) -> Profile {
        self.proof.profile
    }
    pub fn abi(&self) -> Abi {
        self.proof.abi
    }
    pub fn image(&self) -> &[u8] {
        &self.proof.bytes[..self.proof.length]
    }

    /// Transport the original result along byte equality, including length.
    /// The view borrows the **new** bytes and the original map. It says
    /// nothing about a loader, the address of a future call, or permissions.
    /// The host must keep the bytes immutable and bind that call separately.
    pub fn bind<'a>(
        &'a self,
        profile: Profile,
        abi: Abi,
        image: &'a [u8],
    ) -> Result<Checked<'a>, Error> {
        if self.profile() != profile || self.abi() != abi || self.image() != image {
            return Err(Error::Code);
        }
        Ok(Checked {
            profile,
            abi,
            image,
            table: self.table,
            map: &self.proof.map[..self.proof.states],
        })
    }
}

/// The same evidence with an immutable host-owned policy. The supplied
/// allocation becomes the sole source of policy bytes for every view.
#[cfg(feature = "shared")]
#[derive(Debug)]
pub struct SharedCode {
    table: alloc::sync::Arc<[u8]>,
    proof: Encoding,
}

#[cfg(feature = "shared")]
impl SharedCode {
    pub fn check(
        profile: Profile,
        abi: Abi,
        image: &[u8],
        table: alloc::sync::Arc<[u8]>,
        certificate: &[u8],
    ) -> Result<Self, Error> {
        let proof = Retained::check(profile, abi, image, &table, certificate)?.proof;
        Ok(Self { table, proof })
    }

    pub fn view(&self) -> Retained<'_> {
        Retained {
            table: &self.table,
            proof: self.proof.clone(),
        }
    }

    pub(super) fn policy(&self) -> &alloc::sync::Arc<[u8]> {
        &self.table
    }
}
