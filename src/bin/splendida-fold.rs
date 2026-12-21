//! Work only on bounded input snapshots. Never map any bytes for execution.
#![forbid(unsafe_code)]
use splendida::fold::{self, Abi, MAX_CERTIFICATE, MAX_IMAGE, MAX_TABLE};
use std::{
    env,
    fs::File,
    io::{self, IsTerminal, Read, Write},
    path::Path,
    process::ExitCode,
};

fn snapshot(path: &Path, max: usize) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    let file = File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    file.take((max + 1) as u64).read_to_end(&mut out)?;
    Ok(out)
}

fn run() -> io::Result<u8> {
    let mut args = env::args_os().skip(1);
    let generate = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("prove") => true,
        Some("check") => false,
        _ => return Ok(3),
    };
    let abi = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("sysv") => Abi::SystemV,
        Some("windows") => Abi::Windows,
        _ => return Ok(3),
    };
    let (Some(table), Some(image), None) = (args.next(), args.next(), args.next()) else {
        return Ok(3);
    };
    if (generate && io::stdout().is_terminal()) || (!generate && io::stdin().is_terminal()) {
        return Ok(3);
    }
    let table = snapshot(Path::new(&table), MAX_TABLE)?;
    let image = snapshot(Path::new(&image), MAX_IMAGE)?;
    let result = if generate {
        fold::prove(abi, &image, &table).map(Some)
    } else {
        let mut input = Vec::with_capacity(MAX_CERTIFICATE + 1);
        io::stdin()
            .lock()
            .take((MAX_CERTIFICATE + 1) as u64)
            .read_to_end(&mut input)?;
        fold::check(abi, &image, &table, &input).map(|_| None)
    };
    match result {
        Ok(Some(cert)) => {
            let mut out = io::stdout().lock();
            out.write_all(cert.as_bytes())?;
            out.flush()?;
            Ok(0)
        }
        Ok(None) => Ok(0),
        Err(e) => {
            writeln!(io::stderr().lock(), "SF01\t{e:?}")?;
            Ok(match e {
                fold::Error::Table | fold::Error::Code | fold::Error::Certificate => 2,
                _ => 1,
            })
        }
    }
}

fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or(3))
}
