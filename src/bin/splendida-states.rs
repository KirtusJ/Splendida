//! Proof search or minimum-state verification, reading only inert bytes.
#![forbid(unsafe_code)]
use splendida::{
    fold::MAX_TABLE,
    states::{self, Error, MAX_EVIDENCE},
};
use std::{
    env,
    fs::File,
    io::{self, IsTerminal, Read, Write},
    process::ExitCode,
};

fn limited(r: impl Read, n: usize) -> io::Result<Vec<u8>> {
    let mut data = Vec::new();
    r.take((n + 1) as u64).read_to_end(&mut data)?;
    Ok(data)
}

fn run() -> io::Result<u8> {
    let mut args = env::args_os().skip(1);
    enum Action {
        Prove,
        Check,
        Explain,
        Exact,
    }
    let action = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("prove") => Action::Prove,
        Some("check") => Action::Check,
        Some("explain") => Action::Explain,
        Some("exact") => Action::Exact,
        _ => return Ok(3),
    };
    let Some(path) = args.next() else {
        return Ok(3);
    };
    let prove = matches!(action, Action::Prove);
    let mut minimum = 1;
    if !prove {
        let Some(arg) = args.next() else { return Ok(3) };
        let Some(n) = arg.to_str().and_then(|a| a.parse::<u8>().ok()) else {
            return Ok(3);
        };
        if n.to_string().as_str() != arg || !(1..=states::LIMIT as u8).contains(&n) {
            return Ok(3);
        }
        minimum = n;
    }
    if args.next().is_some()
        || if prove {
            io::stdout().is_terminal()
        } else {
            io::stdin().is_terminal()
        }
    {
        return Ok(3);
    }
    let f = File::open(path)?;
    if !f.metadata()?.is_file() {
        return Ok(3);
    }
    let table = limited(f, MAX_TABLE)?;
    let out = if prove {
        states::prove(&table).map(Some)
    } else {
        let data = limited(io::stdin().lock(), MAX_EVIDENCE)?;
        match states::check(&table, &data, minimum) {
            Ok(result) => {
                let exact = result.exact_minimum().map(|c| c.count());
                match action {
                    Action::Exact if exact != Some(minimum) => {
                        writeln!(io::stderr().lock(), "SL01\texact minimum {minimum} not established (lower {}, policy upper {})", result.verified_lower_bound(), result.policy_upper_bound())?;
                        return Ok(1);
                    }
                    Action::Explain => {
                        let mut w = io::stdout().lock();
                        let answer = exact.map_or_else(|| "null".into(), |n| n.to_string());
                        writeln!(w, "{{\"verified_lower_bound\":{},\"policy_upper_bound\":{},\"exact_minimum\":{}}}",result.verified_lower_bound(),result.policy_upper_bound(),answer)?;
                        w.flush()?;
                    }
                    _ => {}
                }
                Ok(None)
            }
            Err(e) => Err(e),
        }
    };
    match out {
        Ok(Some(c)) => {
            let mut w = io::stdout().lock();
            w.write_all(c.as_bytes())?;
            w.flush()?;
            Ok(0)
        }
        Ok(None) => Ok(0),
        Err(e) => {
            writeln!(io::stderr().lock(), "SL01\t{e:?}")?;
            Ok(match e {
                Error::UnequalCount { .. }
                | Error::Collision { .. }
                | Error::Insufficient { .. } => 1,
                Error::Malformed | Error::Table | Error::SearchScope => 2,
                _ => 3,
            })
        }
    }
}

fn main() -> ExitCode {
    ExitCode::from(run().unwrap_or(3))
}
