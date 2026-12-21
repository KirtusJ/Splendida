//! Read-only policy compiler and verifier. Only fixed, inert bytes.
#![forbid(unsafe_code)]
use splendida::{
    fold::Abi,
    packed::{check, derive, Error, Layout, MAX_IMAGE, MAX_POLICY},
};
use std::{
    env,
    ffi::OsString,
    fs::File,
    io::{self, IsTerminal, Read, Write},
    process::ExitCode,
};

fn limited(r: impl Read, limit: usize) -> io::Result<Vec<u8>> {
    let mut data = Vec::with_capacity(limit + 1);
    r.take((limit + 1) as u64).read_to_end(&mut data)?;
    Ok(data)
}

fn file(p: OsString, n: usize) -> io::Result<Vec<u8>> {
    let f = File::open(p)?;
    if !f.metadata()?.is_file() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    limited(f, n)
}

fn run() -> io::Result<u8> {
    let mut args = env::args_os().skip(1);
    let make = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("derive") => true,
        Some("check") => false,
        _ => return Ok(3),
    };
    let mode = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("p32") => Layout::P32,
        Some("p64") => Layout::P64,
        _ => return Ok(3),
    };
    let stdin = io::stdin();
    if stdin.is_terminal() {
        return Ok(3);
    }
    let issue = if make {
        if args.next().is_some() || io::stdout().is_terminal() {
            return Ok(3);
        }
        let raw = limited(stdin.lock(), MAX_POLICY)?;
        match derive(mode, &raw) {
            Ok(proposal) => {
                let mut out = io::stdout().lock();
                out.write_all(proposal.as_bytes())?;
                out.flush()?;
                return Ok(0);
            }
            Err(e) => e,
        }
    } else {
        let abi = match args.next().as_deref().and_then(|s| s.to_str()) {
            Some("sysv") => Abi::SystemV,
            Some("windows") => Abi::Windows,
            _ => return Ok(3),
        };
        let (Some(tp), Some(code), None) = (args.next(), args.next(), args.next()) else {
            return Ok(3);
        };
        let policy = file(tp, MAX_POLICY)?;
        let image = file(code, MAX_IMAGE)?;
        let data = limited(stdin.lock(), mode.bytes())?;
        match check(mode, abi, &policy, &image, &data) {
            Ok(_) => return Ok(0),
            Err(e) => e,
        }
    };
    writeln!(io::stderr().lock(), "{mode:?}\t{issue:?}")?;
    Ok(if matches!(issue, Error::Mismatch { .. }) {
        1
    } else {
        2
    })
}

fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or(3))
}
