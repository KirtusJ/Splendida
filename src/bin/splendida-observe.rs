//! Count-only comparison. This process can return a checked disproof.
#![forbid(unsafe_code)]
mod io_fold;
use io_fold::Request;
use splendida::fold::observe::{self, Error, Finding, MAX_EVIDENCE};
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
    } = io_fold::request("compare", false)?;
    if profile != splendida::fold::Profile::Ef01 {
        return Ok(3);
    }
    let result = if generate {
        match observe::compare(abi, &image, &table) {
            Ok(evidence) => {
                io_fold::send(evidence.as_bytes())?;
                Ok(evidence.finding())
            }
            Err(e) => Err(e),
        }
    } else {
        let proof = io_fold::evidence(MAX_EVIDENCE)?;
        observe::check(abi, &image, &table, &proof).map(|receipt| receipt.finding())
    };
    match result {
        Ok(Finding::EqualCounts) => Ok(0),
        Ok(Finding::Different { .. }) => Ok(4),
        Err(e) => {
            writeln!(io::stderr().lock(), "observe\t{e:?}")?;
            Ok(match e {
                Error::NotClosed | Error::NotFirstDifference => 1,
                Error::Code | Error::Format | Error::Table => 2,
                Error::Search => 3,
            })
        }
    }
}

fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or(3))
}
