//! Work only on bounded input snapshots. Never map any bytes for execution.
#![forbid(unsafe_code)]
mod io_fold;
use io_fold::Request;
use splendida::fold::{self, MAX_CERTIFICATE};
use std::{
    io::{self, Write},
    process::ExitCode,
};

fn run() -> io::Result<u8> {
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
