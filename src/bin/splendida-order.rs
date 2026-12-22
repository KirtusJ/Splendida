//! Standalone producer, evidence inspector and batch receiver for SPO1.
#![forbid(unsafe_code)]
#[path = "order/batch.rs"]
mod batch;
mod regular;
#[path = "order/search.rs"]
mod search;
use splendida::order::{Error, Report, Sign, Verdict, Workspace, EVIDENCE_BYTES, STATEMENT_BYTES};
use std::ffi::OsStr;
use std::{
    env,
    io::{self, Read, Write},
    process::ExitCode,
};

const HELP: &str = "splendida-order solve CLAIM | check CLAIM EVIDENCE | show CLAIM | batch WORKERS\n\
Use - for at most one stdin operand. Batch reads a length-delimited stream on stdin. See docs/order.md.";
const BAD: u8 = 1;
const REFUTED: u8 = 2;
const UNKNOWN: u8 = 3;
fn read(path: &OsStr, max: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    let mut input: Box<dyn Read> = if path == "-" {
        Box::new(io::stdin().lock())
    } else {
        Box::new(regular::open(path).map_err(|e| e.to_string())?)
    };
    input
        .by_ref()
        .take((max + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    Ok(bytes)
}
fn infix(expr: &str) -> String {
    let mut stack = vec![];
    for x in expr.split(' ') {
        if matches!(x, "+" | "-" | "*") {
            let (Some(b), Some(a)) = (stack.pop(), stack.pop()) else {
                return String::from("?");
            };
            stack.push(format!("({a} {x} {b})"));
        } else {
            stack.push(x.to_owned())
        }
    }
    stack.pop().unwrap_or_default()
}
fn describe(ws: &mut Workspace, raw: &[u8]) -> Result<String, Error> {
    use std::fmt::Write;
    let q = ws.read(raw)?;
    let mut s = String::from("Statement (exact bytes)\n");
    s.push_str(std::str::from_utf8(raw).map_err(|_| Error::Syntax)?);
    let _ = writeln!(s, "Reading aid ({:?})", q.domain());
    for (i, (kind, e)) in q.clauses().enumerate() {
        let label = if i == q.goal() {
            "goal".to_string()
        } else {
            i.to_string()
        };
        let op = match kind {
            Sign::Eq => "=",
            Sign::Ge => ">=",
            Sign::Gt => ">",
        };
        let _ = writeln!(s, "{label}  {} {op} 0", infix(e));
    }
    Ok(s)
}
fn status(v: Result<Report, Error>) -> (u8, String) {
    match v {
        Ok(r) if r.verdict == Verdict::Proved => (0, format!(
            "PROVED  domain={:?} scale={} summands={} used_mask={:#04x} strict_summand={} products={}",
            r.domain, r.scale, r.summands, r.used, r.strict, r.products
        )),
        Ok(r) => (REFUTED, format!("REFUTED  domain={:?} products={}",r.domain,r.products)),
        Err(Error::Limit(l)) => (UNKNOWN,format!("INCONCLUSIVE  {l:?} limit")),
        Err(Error::Disagreement) => (BAD, "INTERNAL ERROR  identity and point disagree".into()),
        Err(e) => (BAD,format!("REJECTED  {e:?}")),
    }
}
fn publish(text: &[u8], code: u8) -> Result<u8, String> {
    let mut out = io::stdout().lock();
    out.write_all(text)
        .and_then(|_| out.flush())
        .map_err(|e| e.to_string())?;
    Ok(code)
}
fn reject(e: Error) -> Result<u8, String> {
    let (code, why) = status(Err(e));
    eprintln!("{why}");
    Ok(code)
}
fn run() -> Result<u8, String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let op = args.first().and_then(|s| s.to_str()).unwrap_or("");
    if op == "batch" && args.len() == 2 {
        return batch::run(&args[1]);
    }
    match (op, args.len()) {
        ("check", 3) if args[1] == "-" && args[2] == "-" => return Err(HELP.into()),
        ("solve" | "show", 2) | ("check", 3) => (),
        _ => return Err(HELP.into()),
    }
    let stmt = read(&args[1], STATEMENT_BYTES)?;
    let mut ws = Workspace::<64>::new();
    if op == "solve" {
        let proposed = match search::propose(&mut ws, &stmt) {
            Ok(Some(bytes)) => bytes,
            Ok(None) => {
                eprintln!("INCONCLUSIVE  bounded search found no evidence");
                return Ok(UNKNOWN);
            }
            Err(e) => return reject(e),
        };
        return match ws.check(&stmt, &proposed) {
            Ok(r) => publish(
                &proposed,
                if r.report().verdict == Verdict::Refuted {
                    REFUTED
                } else {
                    0
                },
            ),
            Err(e) => reject(e),
        };
    }
    let mut echo = match describe(&mut ws, &stmt) {
        Ok(s) => s,
        Err(e) => return reject(e),
    };
    if op == "show" {
        return publish(echo.as_bytes(), 0);
    }
    let proof = read(&args[2], EVIDENCE_BYTES)?;
    let r = ws.check(&stmt, &proof).map(|r| r.report());
    let (code, line) = status(r);
    if r.is_ok() {
        echo.push_str("Evidence after the bound statement\n");
        let rest = proof.get(5 + stmt.len()..).ok_or("evidence boundary")?;
        echo.push_str(std::str::from_utf8(rest).map_err(|_| "evidence encoding")?);
    }
    echo.push_str(&line);
    echo.push('\n');
    publish(echo.as_bytes(), code)
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => ExitCode::from(code),
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::from(BAD)
        }
    }
}
