use std::fs::File;
use std::io::Seek;
use std::process::{Command, Output};

const CLAIM: &str = "examples/order/absorb.spo1";
const PROOF: &str = "examples/order/absorb.spe1";

// A cloned handle shares the file offset. This observes reads without
// depending on a pipe timeout or scheduling delays.
fn invoke(args: &[&str], stdin: &str) -> (Output, u64) {
    let mut file = File::open(stdin).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_splendida-order"))
        .args(args)
        .stdin(file.try_clone().unwrap())
        .output()
        .unwrap();
    (output, file.stream_position().unwrap())
}

#[test]
fn usage_errors_leave_stdin_untouched() {
    for args in [
        &["batch", "0"][..],
        &["batch", "33"],
        &["batch", "-1"],
        &["batch", "1", "extra"],
        &["check", "-", "-"],
        &["check", "-"],
        &["unknown", "-"],
    ] {
        let (out, consumed) = invoke(args, CLAIM);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert_eq!(consumed, 0, "{args:?}");
        assert!(out.stdout.is_empty() && !out.stderr.is_empty(), "{args:?}");
    }
}

#[test]
fn both_worker_bounds_reach_the_frame_parser() {
    // The claim is valid SPO1 but lacks an SPB1 frame.
    for workers in ["1", "32"] {
        let (out, consumed) = invoke(&["batch", workers], CLAIM);
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(consumed, std::fs::metadata(CLAIM).unwrap().len());
        assert!(out.stdout.is_empty() && !out.stderr.is_empty());
    }
}

#[test]
fn check_accepts_either_stdin_position() {
    for (args, input) in [
        (["check", "-", PROOF], CLAIM),
        (["check", CLAIM, "-"], PROOF),
    ] {
        let (out, consumed) = invoke(&args, input);
        assert!(out.status.success(), "{args:?}");
        assert_eq!(consumed, std::fs::metadata(input).unwrap().len());
        assert!(String::from_utf8(out.stdout).unwrap().contains("PROVED"));
    }
}
