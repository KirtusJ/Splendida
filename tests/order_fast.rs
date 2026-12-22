use splendida::order::{Error, Limit, Report, Verdict, Workspace, PRODUCTS};

fn prove<const N: usize>(ws: &mut Workspace<N>, s: &str, tail: &str) -> Result<Report, Error> {
    let p = format!("SPE1\n{s}at {tail}\n");
    ws.check(s.as_bytes(), p.as_bytes()).map(|r| r.report())
}

#[test]
fn malformed_text_precedes_a_binding_error() {
    let mut ws = Workspace::<1>::new();
    let s = b"SPO1 R x\ngoal ge x\n";
    for tag in ["SPE1", "SPX1"] {
        let prefix = format!("{tag}\nSPO1 Z x\ngoal ge x\n");
        let good = format!("{prefix}at 0\n");
        assert_eq!(ws.check(s, good.as_bytes()), Err(Error::Binding));
        for bad in [
            " at 0\n", "\nat 0\n", "at  0\n", "at 0 \n", "at 0\n\n", "at 0",
        ] {
            let p = format!("{prefix}{bad}");
            assert_eq!(ws.check(s, p.as_bytes()), Err(Error::Syntax));
        }
        for b in (0..=31).chain(127..=255).filter(|&b| b != b'\n') {
            let mut p = good.as_bytes().to_vec();
            p[5] = b;
            assert_eq!(ws.check(s, &p), Err(Error::Syntax));
            p[5] = b'S';
            p[10] = b'R'; // Exact statement, malformed tail.
            p[prefix.len()] = b;
            assert_eq!(ws.check(s, &p), Err(Error::Syntax));
        }
    }
}

#[test]
fn full_destination_still_checks_arithmetic_first() {
    let mut ws = Workspace::<1>::new();
    // At the subtraction the right key sorts after the only left key.
    for (v, limit) in [(i128::MIN, Limit::Integer), (i128::MIN + 1, Limit::Terms)] {
        let s = format!("SPO1 Z x\ngoal ge 1 {v} x * -\n");
        assert_eq!(prove(&mut ws, &s, "0\nscale 1"), Err(Error::Limit(limit)));
    }
    let s = "SPO1 Z x\ngoal eq 0 0 *\n";
    assert_eq!(
        prove(&mut Workspace::<0>::new(), s, "0\nscale 1")
            .unwrap()
            .products,
        0
    );
}

#[test]
fn shrinking_and_empty_prefixes_leave_no_stale_terms() {
    let p = "a b + c + d + e + f + g + h +";
    let s = format!("SPO1 Z a b c d e f g h\nge {p}\neq {p}\ngoal ge a a *\n");
    let proof = format!("0 0 0 0 0 0 0 0\nscale 1\nterm 1 0 0\nideal 1 0 {p} -\nsquare 1 a");
    let mut ws = Workspace::<36>::new();
    for _ in 0..3 {
        let r = prove(&mut ws, &s, &proof).unwrap();
        assert_eq!(r.verdict, Verdict::Proved);
        assert_eq!(
            (r.products, r.used, r.summands),
            (1 + 8 + 64 + 64 + 1, 3, 3)
        );
        assert_eq!(ws.terms(2).collect::<Vec<_>>(), [(2, 1)]);
        assert_eq!(
            prove(&mut ws, &s, &format!("{proof}\nterm 1")),
            Err(Error::Identity)
        );
        let empty = "SPO1 R a\ngoal eq a a -\n";
        assert_eq!(prove(&mut ws, empty, "0\nscale 1").unwrap().products, 0);
        assert!((0..=2).all(|i| ws.terms(i).next().is_none()));
    }
    assert_eq!(
        prove(&mut Workspace::<35>::new(), &s, &proof),
        Err(Error::Limit(Limit::Terms))
    );
}

#[test]
fn all_degrees_through_eight_and_one_step_beyond() {
    // Generate every sorted word of length 0..8. Repeated letters increase
    // a power, and the expected key is computed from the letter positions.
    fn visit(ws: &mut Workspace<1>, expr: &str, key: u32, first: u8, degree: usize) -> usize {
        let s = format!("SPO1 R a b c d e f g h\ngoal ge {expr}\n");
        ws.read(s.as_bytes()).unwrap();
        assert!(ws.terms(0).eq([(key, 1)]));
        if degree == 8 {
            let excess = format!("SPO1 R a b c d e f g h\ngoal ge {expr} h *\n");
            assert_eq!(
                ws.read(excess.as_bytes()).err(),
                Some(Error::Limit(Limit::Degree))
            );
            return 1;
        }
        let mut count = 1;
        for i in first..8 {
            let next = format!("{expr} {} *", char::from(b'a' + i));
            count += visit(ws, &next, key + (1 << (4 * i)), i, degree + 1);
        }
        count
    }
    assert_eq!(visit(&mut Workspace::<1>::new(), "1", 0, 0, 0), 12_870);
}

#[test]
fn exact_pair_budget_even_when_a_later_factor_is_zero() {
    std::thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(|| {
            // P has each variable times each squared variable. Q drops a^3.
            // P² has at most 36 * 36 terms since (sum x)² and (sum x²)²
            // each have 36. The final zero factor contributes no pairs.
            let a = "a b + c + d + e + f + g + h +";
            let b = "a a * b b * + c c * + d d * + e e * + f f * + g g * + h h * +";
            let p = format!("{a} {b} *");
            let q = format!("{p} a a * a * -");
            let zero = format!("1{} 1 -", " 1 *".repeat(46));
            let s = format!("SPO1 R a b c d e f g h\nge {p}\nge {q}\neq {zero}\ngoal ge 0\n");
            let body = format!(
                "0 0 0 0 0 0 0 0\nscale 1{}\nterm 1 1 1 2",
                "\nterm 1 0 0 2".repeat(62)
            );
            let mut ws = Workspace::<1296>::new();
            let r = prove(&mut ws, &s, &body).unwrap();
            assert_eq!(
                r.products,
                72 + 74 + 46 + 62 * (64 + 64 * 64) + 63 + 63 * 63
            );
            assert_eq!((r.products, r.summands, r.used), (PRODUCTS, 63, 7));
            // The next pair would also overflow its coefficient.
            let extra = format!("{body}\nsquare 1 {}", i128::MAX);
            assert_eq!(
                prove(&mut ws, &s, &extra),
                Err(Error::Limit(Limit::Products))
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
