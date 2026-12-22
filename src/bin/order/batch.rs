//! Hosted scheduling. Jobs borrow both byte strings. Only the per-item
//! checker produces verdicts. Do not emit a result before all joins succeed.
use super::{publish, read, status, BAD, REFUTED, UNKNOWN};
use splendida::order::{Error, Report, Workspace, EVIDENCE_BYTES, STATEMENT_BYTES};
use std::{ffi::OsStr, thread};

const _: () = assert!(BAD < 4 && UNKNOWN < 4 && REFUTED < 4);
const MAX_JOBS: usize = 16_384;
const MAX_WORKERS: usize = 32;
const BATCH_BYTES: usize = 32 * 1024 * 1024;
type Job<'a> = (&'a [u8], &'a [u8]);
type Slot = Option<Result<Report, Error>>;

fn take<'a>(s: &mut &'a [u8], n: usize) -> Result<&'a [u8], &'static str> {
    let (a, b) = s.split_at_checked(n).ok_or("short frame")?;
    *s = b;
    Ok(a)
}
fn size(s: &mut &[u8]) -> Result<usize, &'static str> {
    let n = take(s, 4)?.try_into().map_err(|_| "length")?;
    usize::try_from(u32::from_le_bytes(n)).map_err(|_| "length")
}
fn parse(mut s: &[u8]) -> Result<Vec<Job<'_>>, &'static str> {
    if s.len() > BATCH_BYTES || take(&mut s, 4)? != b"SPB1" {
        return Err("batch framing");
    }
    let count = size(&mut s)?;
    if !(1..=MAX_JOBS).contains(&count) {
        return Err("batch job count");
    }
    let mut jobs = Vec::new();
    jobs.try_reserve_exact(count)
        .map_err(|_| "job allocation")?;
    for _ in 0..count {
        let n = size(&mut s)?;
        let m = size(&mut s)?;
        if n > STATEMENT_BYTES || m > EVIDENCE_BYTES {
            return Err("frame limit");
        }
        jobs.push((take(&mut s, n)?, take(&mut s, m)?));
    }
    if !s.is_empty() {
        return Err("trailing batch bytes");
    }
    Ok(jobs)
}

fn replay(jobs: &[Job<'_>], out: &mut [Slot]) {
    let mut ws = Workspace::<64>::new();
    for (&(s, e), slot) in jobs.iter().zip(out) {
        *slot = Some(ws.check(s, e).map(|r| r.report()));
    }
}
fn parallel<F>(jobs: &[Job<'_>], workers: usize, process: F) -> Result<Vec<Slot>, &'static str>
where
    F: Fn(&[Job<'_>], &mut [Slot]) + Sync,
{
    if jobs.is_empty() || !(1..=MAX_WORKERS).contains(&workers) {
        return Err("worker or job count");
    }
    let mut out = Vec::new();
    out.try_reserve_exact(jobs.len())
        .map_err(|_| "slot allocation")?;
    out.resize(jobs.len(), None);
    // Give a single job the same failure boundary as a larger batch.
    // This is a host stack request, not a proof of maximum stack use.
    {
        let chunk = jobs.len().div_ceil(workers);
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            let mut state = Ok(());
            let f = &process;
            for (group, slots) in jobs.chunks(chunk).zip(out.chunks_mut(chunk)) {
                match thread::Builder::new()
                    .stack_size(1024 * 1024)
                    .spawn_scoped(scope, move || f(group, slots))
                {
                    Ok(h) => handles.push(h),
                    Err(_) => {
                        state = Err("worker unavailable");
                        break;
                    }
                }
            }
            for h in handles {
                if h.join().is_err() {
                    state = Err("worker failed")
                }
            }
            state
        })?;
    }
    if out.iter().any(Option::is_none) {
        return Err("unprocessed job");
    }
    Ok(out)
}
pub fn run(raw: &OsStr) -> Result<u8, String> {
    use std::fmt::Write;
    let workers = raw
        .to_str()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|n| (1..=MAX_WORKERS).contains(n))
        .ok_or_else(|| format!("worker count must be in 1..={MAX_WORKERS}"))?;
    let bytes = read(OsStr::new("-"), BATCH_BYTES)?;
    let jobs = parse(&bytes)?;
    let out = parallel(&jobs, workers, replay)?;
    let mut report = String::new();
    let mut flags = [false; 4];
    for (i, v) in out.into_iter().enumerate() {
        let (code, detail) = status(v.ok_or("unprocessed job")?);
        flags[code as usize] = true;
        let _ = writeln!(report, "{i} {detail}");
    }
    let code = [BAD, UNKNOWN, REFUTED]
        .into_iter()
        .find(|n| flags[*n as usize])
        .unwrap_or(0);
    publish(report.as_bytes(), code)
}

#[cfg(test)]
mod tests {
    use super::*;
    const Q: &[u8] = b"SPO1 Z x\ngoal ge x x *\n";
    const P: &[u8] = b"SPE1\nSPO1 Z x\ngoal ge x x *\nat 0\nscale 1\nsquare 1 x\n";
    const LIMIT:&[u8]=b"SPE1\nSPO1 Z x\ngoal ge x x *\nat 170141183460469231731687303715884105727\nscale 1\nsquare 1 x\n";
    #[test]
    fn stable_after_failure_and_permutation() {
        let mut jobs: Vec<_> = (0..79).map(|i| (Q, [P, LIMIT, b""][i % 3])).collect();
        for _ in 0..3 {
            jobs.rotate_left(19);
            let baseline = parallel(&jobs, 1, replay).unwrap();
            assert!(baseline
                .iter()
                .any(|x| matches!(x, Some(Err(Error::Limit(_))))));
            for n in [2, 3, 4, 7, 13] {
                assert_eq!(parallel(&jobs, n, replay).unwrap(), baseline)
            }
        }
        for n in [0, MAX_WORKERS + 1] {
            assert!(parallel(&jobs, n, replay).is_err())
        }
        assert!(parallel(&jobs, 3, |_, _| {}).is_err());
    }

    #[test]
    fn fresh_and_reused_workspaces_agree() {
        let mut files = Vec::new();
        for f in std::fs::read_dir("examples/order").unwrap() {
            let path = f.unwrap().path();
            if path.extension() != Some(OsStr::new("spo1")) {
                continue;
            }
            let p = path.with_extension("spe1");
            let e = if p.is_file() {
                p
            } else {
                path.with_extension("spx1")
            };
            files.push((std::fs::read(path).unwrap(), std::fs::read(e).unwrap()));
        }
        files.sort();
        let mut jobs: Vec<Job<'_>> = vec![];
        for (s, e) in &files {
            for n in 0..e.len() {
                jobs.push((s, &e[..n]));
                jobs.push((s, e));
            }
            jobs.push((Q, LIMIT));
        }
        assert!(jobs.len() > 5000);
        let fresh = parallel(&jobs, 3, |inbox, slots| {
            for (&(s, e), slot) in inbox.iter().zip(slots) {
                *slot = Some(Workspace::<64>::new().check(s, e).map(|r| r.report()))
            }
        })
        .unwrap();
        assert_eq!(parallel(&jobs, 1, replay).unwrap(), fresh);
        jobs.reverse();
        let mut rev = parallel(&jobs, 7, replay).unwrap();
        rev.reverse();
        assert_eq!(rev, fresh);
    }
    #[cfg(panic = "unwind")]
    #[test]
    fn join_every_worker_even_after_failure() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        for workers in [1, 4] {
            assert_eq!(
                parallel(&[(Q, P)], workers, |_, _| panic!("injected")),
                Err("worker failed")
            );
        }
        let done = AtomicUsize::new(0);
        let r = parallel(&[(Q, P), (Q, LIMIT), (Q, P)], 3, |jobs, out| {
            if jobs[0].1 == LIMIT {
                panic!("injected failure")
            }
            replay(jobs, out);
            done.fetch_add(1, Ordering::Relaxed);
        });
        assert_eq!(r, Err("worker failed"));
        assert_eq!(done.load(Ordering::Relaxed), 2);
    }
}
