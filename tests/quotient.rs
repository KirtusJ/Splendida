use splendida::invariant::{check, Next, Rejection};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    pc: u8,
    fault: bool,
}

// Application key: intentionally ignores the fault latch.
#[derive(Clone, Copy, Debug)]
struct ByPc(State);

impl PartialEq for ByPc {
    fn eq(&self, other: &Self) -> bool {
        self.0.pc == other.0.pc
    }
}
impl Eq for ByPc {}

// One transition on success; the next inspection sees the latch.
fn advance(s: State) -> Result<State, &'static str> {
    if s.fault {
        Err("fault")
    } else {
        Ok(State { fault: true, ..s })
    }
}

#[test]
fn stable_key_can_hide_a_reachable_error() {
    let a = State {
        pc: 0,
        fault: false,
    };
    let b = State { fault: true, ..a };

    assert_eq!(ByPc(a), ByPc(b));
    assert_eq!(advance(a), Ok(b));
    assert_eq!(advance(b), Err("fault"));

    let keyed = |s: ByPc| advance(s.0).map(|t| Next::One(ByPc(t)));
    assert_eq!(check(ByPc(a), &[ByPc(a)], keyed), Ok(()));

    // Same rule, full state equality.
    let exact = |s| advance(s).map(Next::One);
    assert_eq!(
        check(a, &[a], exact),
        Err(Rejection::MissingEdge { from: a, to: b })
    );
    assert_eq!(
        check(a, &[a, b], exact),
        Err(Rejection::Local {
            at: b,
            reason: "fault"
        })
    );
}
