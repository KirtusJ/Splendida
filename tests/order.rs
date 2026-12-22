use splendida::order::{Error, Limit, Report, Verdict, Workspace, EVIDENCE_BYTES, STATEMENT_BYTES};

fn run<const N: usize>(ws: &mut Workspace<N>, s: &str, e: &str) -> Result<Report, Error> {
    let p = format!("SPE1\n{s}at {e}\n");
    ws.check(s.as_bytes(), p.as_bytes()).map(|r| r.report())
}
const SAME: &str = "SPO1 Z x\ngoal eq x x -\n";
const BASE: &str = "SPO1 Z x\nge x\ngoal ge x\n";
const ONE: &str = "0\nscale 1\nterm 1 0";
const MIN: &str = "-170141183460469231731687303715884105728";
const MAX: &str = "170141183460469231731687303715884105727";
const INTEGER: Error = Error::Limit(Limit::Integer);

#[test]
fn premise_references_and_weight_signs_are_syntax() {
    let mut ws = Workspace::<64>::new();
    let claim = "SPO1 Z x\neq x\ngoal ge x\n";
    let high = "170141183460469231731687303715884105728";
    let low = "-170141183460469231731687303715884105729";
    for i in ["1", "00", "+0", "-0", MAX, MIN, high, low] {
        for line in [
            format!("term 1 {i}"),
            format!("weighted 1 {i} 1"),
            format!("ideal {i} 1"),
        ] {
            let tail = format!("0\nscale 1\n{line}");
            assert_eq!(run(&mut ws, claim, &tail), Err(Error::Syntax), "{line}");
        }
    }
    for (w, error) in [
        ("0", Error::Syntax),
        (MIN, Error::Syntax),
        (low, Error::Syntax),
        (high, INTEGER),
    ] {
        for tail in [
            format!("0\nscale {w}"),
            format!("0\nscale 1\nterm {w} 0"),
            format!("0\nscale 1\nsquare {w} x"),
            format!("0\nscale 1\nweighted {w} 0 x"),
        ] {
            assert_eq!(run(&mut ws, claim, &tail), Err(error), "{tail}");
        }
    }
    assert_eq!(
        run(&mut ws, claim, &format!("{low}\nscale 1")),
        Err(INTEGER)
    );
    let eight = format!("SPO1 Z x\n{}goal ge x\n", "ge x\n".repeat(8));
    let proof = format!("0\nscale {MAX}\nterm {MAX} 7");
    assert_eq!(run(&mut ws, &eight, &proof).unwrap().used, 0x80);
}

#[test]
fn no_wrapping_proof_or_refutation() {
    let mut w = Workspace::<64>::new();
    // Wrapping would give -1 on the right.
    assert_eq!(
        run(
            &mut w,
            "SPO1 Z x\ngoal ge -1\n",
            &format!("0\nscale 1\nterm {MAX}\nterm {MAX}\nterm 1")
        ),
        Err(INTEGER)
    );
    let s = "SPO1 Z x\ngoal ge x x * x x * +\n";
    let p = format!("SPX1\n{s}at 9223372036854775808\n");
    assert_eq!(w.check(s.as_bytes(), p.as_bytes()), Err(INTEGER));
    // Correct handling of the asymmetric range at -2^127.
    assert!(run(
        &mut w,
        &format!("SPO1 Z x\ngoal eq {MIN} {MIN} -\n"),
        "0\nscale 1"
    )
    .is_ok());
    for e in [
        format!("0 {MIN} -"),
        format!("{MIN} -1 *"),
        format!("{MAX} 1 +"),
        format!("{MAX}0"),
    ] {
        assert_eq!(
            run(&mut w, &format!("SPO1 R x\ngoal ge {e}\n"), "0\nscale 1"),
            Err(INTEGER)
        )
    }
    let s = format!("SPO1 Z x\nge x\ngoal ge x {MAX} *\n");
    assert_eq!(run(&mut w, &s, "0\nscale 2\nterm 1 0"), Err(INTEGER));
    let s = format!("SPO1 Z x\nge x {MAX} *\ngoal ge x\n");
    assert_eq!(run(&mut w, &s, "0\nscale 1\nterm 2 0"), Err(INTEGER));
    assert_eq!(
        run(&mut w, BASE, &format!("0\nscale 1\nsquare 1 {MAX} x +")),
        Err(INTEGER)
    );
}

#[test]
fn no_variable_carry_or_degree_truncation() {
    let mut w = Workspace::<64>::new();
    let p = "x x * x * x * x * x * x * x *";
    let s = format!("SPO1 Z x y\nge y\ngoal ge {p} {p} *\n");
    assert_eq!(
        run(&mut w, &s, "0 0\nscale 1\nterm 1 0"),
        Err(Error::Limit(Limit::Degree))
    );
    let s = format!("SPO1 R x\ngoal eq {p} x * {p} x * -\n");
    assert_eq!(
        run(&mut w, &s, "1\nscale 1"),
        Err(Error::Limit(Limit::Degree))
    );
    let p = p.replace('x', "h");
    let s = format!("SPO1 Z a b c d e f g h\ngoal ge {p}\n");
    assert!(run(
        &mut w,
        &s,
        "0 0 0 0 0 0 0 0\nscale 1\nsquare 1 h h * h * h *"
    )
    .is_ok());
}

#[test]
fn saturation_cancellation_depth_and_reuse() {
    let mut w = Workspace::<4>::new();
    for _ in 0..3 {
        assert!(run(
            &mut w,
            "SPO1 R a b c d\nge a b + c + d +\ngoal ge a b + c + d +\n",
            "1 1 1 1\nscale 1\nterm 1 0"
        )
        .is_ok());
        let s = "SPO1 R a b c d\ngoal ge a b + c + d + 1 +\n";
        assert_eq!(
            run(&mut w, s, "1 1 1 1\nscale 1"),
            Err(Error::Limit(Limit::Terms))
        );
        assert!(run(&mut w, BASE, ONE).is_ok());
        let mut small = Workspace::<2>::new();
        let s = "SPO1 R x y\ngoal eq x y + x y - * x x * y y * - -\n";
        // The x*y terms cancel before the last insertion, so N=2 suffices.
        assert!(run(&mut small, s, "1 0\nscale 1").is_ok());
        // In x²+y+(x-y), x is inserted before y cancels. Three entries
        // are live during accumulation even though the final sum has two.
        let s = "SPO1 R x y\ngoal eq x x * y + x y - + x x * x + -\n";
        assert_eq!(
            run(&mut small, s, "1 0\nscale 1"),
            Err(Error::Limit(Limit::Terms))
        );
        assert!(run(&mut w, s, "1 0\nscale 1").is_ok());
    }
    let stress = format!("SPO1 R x\ngoal eq 0{}\n", " x + x -".repeat(80));
    assert!(run(&mut Workspace::<1>::new(), &stress, "1\nscale 1").is_ok());
    assert_eq!(
        run(&mut Workspace::<0>::new(), BASE, ONE),
        Err(Error::Limit(Limit::Terms))
    );
    for i in [16, 17] {
        let s = format!(
            "SPO1 Z x\ngoal eq x{}{}\n",
            " x".repeat(i - 1),
            " -".repeat(i - 1)
        );
        let r = run(&mut w, &s, "0\nscale 1");
        if i == 16 {
            assert!(r.is_ok())
        } else {
            assert_eq!(r, Err(Error::Limit(Limit::Stack)))
        }
    }
    assert!(run(&mut w, SAME, "0\nscale 1").is_ok());
}

#[test]
fn exact_binding_strictness_and_feasibility() {
    let mut ws = Workspace::<64>::new();
    let p = format!("SPE1\n{BASE}at {ONE}\n");
    let receipt = ws.check(BASE.as_bytes(), p.as_bytes()).unwrap();
    assert_eq!(receipt.statement(), BASE.as_bytes());
    assert_eq!(receipt.evidence(), p.as_bytes());
    let r = receipt.report();
    assert_eq!((r.verdict, r.used, r.summands), (Verdict::Proved, 1, 1));
    for s in [
        BASE.replace("Z", "R"),
        BASE.replace(" x", " y"),
        BASE.replace("goal ge", "goal gt"),
    ] {
        assert_eq!(ws.check(s.as_bytes(), p.as_bytes()), Err(Error::Binding));
    }
    for n in 0..p.len() {
        assert!(ws.check(BASE.as_bytes(), &p.as_bytes()[..n]).is_err())
    }
    for s in [
        format!("{p}\n"),
        p.replace(' ', "  "),
        p.replace(' ', "\t"),
        p.replace('\n', "\r\n"),
        format!("{p}#\n"),
        format!("{p}\0\n"),
    ] {
        assert_eq!(ws.check(BASE.as_bytes(), s.as_bytes()), Err(Error::Syntax));
    }
    for tail in [
        "-1\nscale 1\nterm 1 0",
        "-0\nscale 1\nterm 1 0",
        "00\nscale 1\nterm 1 0",
        "0\nscale 1\nterm 1 1",
        "1\nscale 0",
        "1\nscale -1\nterm -1 0",
        "0\nscale 1\nterm 0 0",
        "0\nscale 1\nideal 0 1",
        "0\nscale 1\nterm 1 0\nterm 1 0",
        "0\nscale 1\nsquare 1 x x",
        "0\nscale 1\nsquare 1 x +",
    ] {
        assert!(run(&mut ws, BASE, tail).is_err(), "{tail}")
    }
    assert_eq!(
        run(
            &mut ws,
            "SPO1 Z x\ngt x\ngt 0 x -\ngoal gt x\n",
            "0\nscale 1\nterm 1 0"
        ),
        Err(Error::Point)
    );
    let weak = BASE.replace("goal ge", "goal gt");
    assert_eq!(
        run(&mut ws, &weak, "1\nscale 1\nterm 1 0"),
        Err(Error::Strictness)
    );
    assert_eq!(
        run(
            &mut ws,
            "SPO1 R x\ngoal gt x x *\n",
            "1\nscale 1\nsquare 1 x"
        ),
        Err(Error::Strictness)
    );
    assert_eq!(
        run(
            &mut ws,
            "SPO1 R x\ngt x\ngoal gt x x * x *\n",
            "1\nscale 1\nweighted 1 0 x"
        ),
        Err(Error::Strictness)
    );
    assert_eq!(
        run(
            &mut ws,
            "SPO1 R x\neq x\ngoal gt x\n",
            "0\nscale 1\nideal 0 1"
        ),
        Err(Error::Strictness)
    );
    let s = "SPO1 Z x\ngoal gt x\n";
    for (tail, e) in [
        ("1\n", Error::Counterexample),
        ("0\nscale 1\n", Error::Syntax),
    ] {
        let p = format!("SPX1\n{s}at {tail}");
        assert_eq!(ws.check(s.as_bytes(), p.as_bytes()), Err(e))
    }
}

#[test]
fn deterministic_caps() {
    let mut w = Workspace::<64>::new();
    assert_eq!(
        w.check(&vec![0; STATEMENT_BYTES + 1], b""),
        Err(Error::Limit(Limit::Statement))
    );
    assert_eq!(
        w.check(SAME.as_bytes(), &vec![0; EVIDENCE_BYTES + 1]),
        Err(Error::Limit(Limit::Evidence))
    );
    assert_eq!(
        run(&mut w, BASE, "0\nscale 1\nterm 1 0 0 0 0 0 0 0 0 0"),
        Err(Error::Limit(Limit::Factors))
    );
    assert_eq!(
        run(
            &mut w,
            BASE,
            &format!("0\nscale 1{}", "\nterm 1 0".repeat(65))
        ),
        Err(Error::Limit(Limit::Lines))
    );
    // 84 cubic monomials. Squaring has 924 terms, so a large caller
    // workspace reaches the multiply budget rather than the default term cap.
    std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(|| {
            let e = "a b + c + d + e + f + g +";
            let s = format!("SPO1 Z a b c d e f g\nge {e} {e} * {e} *\ngoal ge 0\n");
            let mut w = Workspace::<1024>::new();
            assert_eq!(
                run(
                    &mut w,
                    &s,
                    &format!("0 0 0 0 0 0 0\nscale 1{}", "\nterm 1 0 0".repeat(64))
                ),
                Err(Error::Limit(Limit::Products))
            );
            assert!(run(&mut w, BASE, ONE).is_ok());
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn failed_sum_is_not_a_premise_in_the_next_check() {
    let mut w = Workspace::<64>::new();
    assert_eq!(
        run(&mut w, BASE, "0\nscale 1\nterm 1 0\nterm 1 1"),
        Err(Error::Syntax)
    );
    assert_eq!(run(&mut w, BASE, "0\nscale 1"), Err(Error::Identity));
    assert!(run(&mut w, BASE, ONE).is_ok());
}

#[test]
fn fixed_scratch_size() {
    let n = std::mem::size_of::<Workspace<64>>();
    println!("workspace bytes {n}");
    assert!(n < 40 * 1024);
}
