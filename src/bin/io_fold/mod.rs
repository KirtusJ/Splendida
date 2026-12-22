#[path = "../regular/mod.rs"]
mod regular;
use splendida::fold::{Abi, Profile, MAX_TABLE};
use std::{
    env,
    io::{self, IsTerminal, Read, Write},
    path::Path,
};

pub(super) fn snapshot(path: &Path, max: usize) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    let file = regular::open(path)?;
    file.take((max + 1) as u64).read_to_end(&mut out)?;
    Ok(out)
}

pub struct Request {
    pub profile: Profile,
    pub abi: Abi,
    pub image: Vec<u8>,
    pub table: Vec<u8>,
    pub generate: bool,
}

/// Read the two receiver inputs once. Programs supplied here remain data.
pub fn request(verb: &str, allow_register: bool) -> io::Result<Request> {
    let mut args = env::args_os().skip(1);
    let generate = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some(v) if v == verb => true,
        Some("check") => false,
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    };
    operands(args, generate, allow_register)
}

pub fn operands(
    mut args: impl Iterator<Item = std::ffi::OsString>,
    generate: bool,
    allow_register: bool,
) -> io::Result<Request> {
    let mut target = args.next();
    let profile = if allow_register && target.as_deref() == Some(std::ffi::OsStr::new("er01")) {
        target = args.next();
        Profile::Er01
    } else {
        Profile::Ef01
    };
    let abi = match target.as_deref().and_then(|s| s.to_str()) {
        Some("sysv") => Abi::SystemV,
        Some("windows") => Abi::Windows,
        _ => return Err(io::ErrorKind::InvalidInput.into()),
    };
    let (Some(table), Some(image), None) = (args.next(), args.next(), args.next()) else {
        return Err(io::ErrorKind::InvalidInput.into());
    };
    if (generate && io::stdout().is_terminal()) || (!generate && io::stdin().is_terminal()) {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    let table = snapshot(Path::new(&table), MAX_TABLE)?;
    let image = snapshot(Path::new(&image), profile.image_bound())?;
    Ok(Request {
        profile,
        abi,
        image,
        table,
        generate,
    })
}

pub fn evidence(max: usize) -> io::Result<Vec<u8>> {
    let mut input = Vec::with_capacity(max + 1);
    io::stdin()
        .lock()
        .take((max + 1) as u64)
        .read_to_end(&mut input)?;
    Ok(input)
}

pub fn send(data: &[u8]) -> io::Result<()> {
    let mut out = io::stdout().lock();
    out.write_all(data)?;
    out.flush()
}
