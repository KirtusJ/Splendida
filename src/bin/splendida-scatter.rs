//! Verify transfer of one EF01 proof to one proposed EW01 image.
#![forbid(unsafe_code)]
use splendida::fold::{self, scatter, Abi};
use std::{
    env,
    fs::File,
    io::{self, IsTerminal, Read, Write},
    path::Path,
    process::ExitCode,
};

fn snapshot(path: &Path, max: usize) -> io::Result<Vec<u8>> {
    let f = File::open(path)?;
    if !f.metadata()?.is_file() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    let mut v = Vec::new();
    f.take((max + 1) as u64).read_to_end(&mut v)?;
    Ok(v)
}

fn run() -> io::Result<u8> {
    let mut args = env::args_os().skip(1);
    if args.next().as_deref() != Some(std::ffi::OsStr::new("check")) || io::stdin().is_terminal() {
        return Ok(3);
    }
    let abi = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("sysv") => Abi::SystemV,
        Some("windows") => Abi::Windows,
        _ => return Ok(3),
    };
    let (Some(t), Some(c), Some(p), None) = (args.next(), args.next(), args.next(), args.next())
    else {
        return Ok(3);
    };
    let policy = snapshot(Path::new(&t), fold::MAX_TABLE)?;
    let counting = snapshot(Path::new(&c), fold::MAX_IMAGE)?;
    let evidence = snapshot(Path::new(&p), fold::MAX_CERTIFICATE)?;
    let prior = match fold::check(abi, &counting, &policy, &evidence) {
        Ok(f) => f,
        Err(e) => {
            writeln!(io::stderr(), "EF01 {e:?}")?;
            return Ok(2);
        }
    };
    let mut bytes = Vec::new();
    io::stdin()
        .lock()
        .take((scatter::MAX_IMAGE + 1) as u64)
        .read_to_end(&mut bytes)?;
    if let Err(e) = scatter::transfer(prior, &bytes) {
        writeln!(io::stderr(), "EW01 {e:?}")?;
        return Ok(1);
    }
    Ok(0)
}
fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or(3))
}
