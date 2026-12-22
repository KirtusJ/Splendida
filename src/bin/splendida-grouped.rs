//! Verify one grouped program, policy and exact row bytes. No execution.
#![forbid(unsafe_code)]
mod regular;
use splendida::{
    fold::Abi,
    grouped::{check, check_fenced, MAX_FENCED},
    packed::{MAX_DATA, MAX_POLICY},
};
use std::{
    env,
    ffi::OsString,
    io::{self, IsTerminal, Read, Write},
    process::ExitCode,
};

fn limited(r: impl Read, limit: usize) -> io::Result<Vec<u8>> {
    let mut data = Vec::with_capacity(limit + 1);
    r.take((limit + 1) as u64).read_to_end(&mut data)?;
    Ok(data)
}

fn file(p: OsString, n: usize) -> io::Result<Vec<u8>> {
    let f = regular::open(p)?;
    limited(f, n)
}

fn run() -> io::Result<u8> {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let fenced = args.first().is_some_and(|x| x == "--fenced");
    let [abi, k, p, c] = &args[usize::from(fenced)..] else {
        return Ok(3);
    };
    let a = match abi.to_str() {
        Some("windows") => Abi::Windows,
        Some("sysv") => Abi::SystemV,
        _ => return Ok(3),
    };
    let steps = match k.to_str().map(str::as_bytes) {
        Some([d @ b'2'..=b'8']) => d - b'0',
        _ => return Ok(3),
    };
    let stdin = io::stdin();
    if stdin.is_terminal() {
        return Ok(3);
    }
    let policy = file(p.clone(), MAX_POLICY)?;
    let code = file(c.clone(), MAX_FENCED)?;
    let data = limited(stdin.lock(), MAX_DATA)?;
    let result = if fenced {
        check_fenced(a, steps, &policy, &code, &data).map(|_| ())
    } else {
        check(a, steps, &policy, &code, &data).map(|_| ())
    };
    match result {
        Ok(_) => Ok(0),
        Err(e) => {
            writeln!(io::stderr().lock(), "{e:?}")?;
            Ok(2)
        }
    }
}
fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or(3))
}
