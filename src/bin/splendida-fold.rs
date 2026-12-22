//! Work only on bounded input snapshots. Never map any bytes for execution.
#![forbid(unsafe_code)]
mod io_fold;
use io_fold::Request;
use splendida::fold::{self, MAX_CERTIFICATE};
use std::{
    io::{self, Write},
    process::ExitCode,
};

fn contraction(generate: bool) -> io::Result<u8> {
    use fold::runs::{self, Contraction};
    use std::io::IsTerminal;
    let mut args = std::env::args_os().skip(2);
    let (Some(file), None) = (args.next(), args.next()) else {
        return Ok(3);
    };
    if (generate && io::stdout().is_terminal()) || (!generate && io::stdin().is_terminal()) {
        return Ok(3);
    }
    let data = io_fold::snapshot(std::path::Path::new(&file), fold::MAX_TABLE)?;
    let verdict = if generate {
        runs::minimum(&data).map(Some)
    } else {
        let marked = io_fold::evidence(256)?;
        Contraction::derive(&data, &marked).map(|_| None)
    };
    match verdict {
        Ok(Some(selection)) => {
            io_fold::send(selection.special())?;
            Ok(0)
        }
        Ok(None) => Ok(0),
        Err(e) => {
            writeln!(io::stderr().lock(), "FT01 {e:?}")?;
            Ok(if matches!(e, runs::Error::Pair { .. }) {
                1
            } else {
                2
            })
        }
    }
}
// Additional property on the same verified table and representation.
// Exit 1 means a specific mismatching cell, 2 a malformed premise.
fn fault() -> io::Result<u8> {
    use fold::first_fault::{Error, FirstFault};
    let mut args = std::env::args_os().skip(2);
    let Some(q) = args.next() else { return Ok(3) };
    let Some(q) = q.to_str() else { return Ok(3) };
    let Ok(state) = q.parse::<u8>() else {
        return Ok(3);
    };
    if state.to_string() != q {
        return Ok(3);
    }
    let Request {
        profile,
        abi,
        image,
        table,
        ..
    } = io_fold::operands(args, false, true)?;
    let cert = io_fold::evidence(MAX_CERTIFICATE)?;
    let program = match fold::check_profile(profile, abi, &image, &table, &cert) {
        Ok(p) => p,
        Err(e) => {
            writeln!(io::stderr().lock(), "SF01\t{e:?}")?;
            return Ok(if matches!(e, fold::Error::Step { .. }) {
                1
            } else {
                2
            });
        }
    };
    match FirstFault::check(&table, state).and_then(|law| law.representative(&program)) {
        Ok(_) => Ok(0),
        Err(e) => {
            writeln!(io::stderr().lock(), "first-fault\t{e:?}")?;
            Ok(if matches!(e, Error::Mismatch { .. }) {
                1
            } else {
                2
            })
        }
    }
}

fn run() -> io::Result<u8> {
    match std::env::args_os()
        .nth(1)
        .as_deref()
        .and_then(|n| n.to_str())
    {
        Some("check-fault") => return fault(),
        Some("protect") => return contraction(true),
        Some("contract") => return contraction(false),
        _ => {}
    }
    let Request {
        profile,
        abi,
        image,
        table,
        generate,
    } = io_fold::request("prove", true)?;
    let result = if generate {
        fold::prove_profile(profile, abi, &image, &table).map(Some)
    } else {
        let input = io_fold::evidence(MAX_CERTIFICATE)?;
        fold::check_profile(profile, abi, &image, &table, &input).map(|_| None)
    };
    match result {
        Ok(Some(cert)) => {
            io_fold::send(cert.as_bytes())?;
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
