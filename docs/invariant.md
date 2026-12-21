# Finite invariants

The [library](../src/invariant.rs) checks a proposed set of states against **your** transition rule. It has no knowledge of an instruction set. A system may have infinitely many states. Only the supplied candidate needs to be finite.

This is an experimental Rust API. The SP01 command still takes exactly one binary request. A state list cannot be passed to that command.

## What you supply

* One initial state.
* A stable rule that inspects the state, checks the local obligation and produces an error or exactly one of `Stop`, `One(s)`, `Both(s,t)`. Stop means the state is valid and cannot continue. A failed inspection must produce an error.
* A slice of states. Enumeration order and repetitions do not affect acceptance. The first diagnostic can depend on the order.

`check` requires the initial state to occur and checks every listed state, including the unreachable ones. Each required successor must also occur. It returns the first local error, missing start or missing successor it encounters. A rejected candidate may contain just one unrelated bad state.

`explore` is an optional breadth-first search. Supply a mutable buffer. It writes each new state once, returns the occupied prefix on success and distinguishes exhaustion from an inspection error. Only the prefix matters. Never take the contents of the buffer after an error as a proof. A conservative model can admit an impossible path to a bad state.

`check` and `explore` both take a state type that implements `Copy + Eq`. Use structural equality over every field that can change the checked property or successors. Deriving equality over a type that omits the stack, for instance, cannot justify a claim about return targets. Treat the rule as part of the trusted implementation. Interior mutability, hidden input or incorrect equality can invalidate the reasoning even if Rust accepts the program.

The [fault-latch example](../tests/quotient.rs) uses equality of program counters alone. It is a stable equivalence relation. A step sets a fault at the same counter. The singleton passes even though a second step would report an error. The checker only inspects the representative it was given.

For a reduced state key, equal states must agree on local success and on the set of successor keys. With an abstract machine there is a second obligation. The initial concrete state must be represented, and each successful abstract step must cover every concrete step it represents, including possible errors. An abstract step may admit additional successors. If the receiver cannot justify this relation, the conclusion concerns the abstract system alone.

## Worked example

```rust
use splendida::invariant::{check, explore, Next};

let step = |s| match s {
    0 => Ok(Next::One(1)),
    1 => Ok(Next::Both(0, 2)),
    2 => Ok(Next::Stop),
    _ => Err("unknown state"),
};
let mut buffer = [0; 3];
let list = explore(0, &mut buffer, step).unwrap();
assert_eq!(check(0, list, step), Ok(()));
assert!(check(0, &[0, 1], step).is_err());
```

The path 0 → 1 → 0 can repeat forever. Its existence is consistent with every finite prefix satisfying the local obligation.

For a candidate of length n the checker makes at most n inspections and 2n + 1 linear membership tests. The search uses at most the supplied capacity in inspections, with at most two linear tests per inspection. Both favor small state sets. They allocate no heap. Bounds exclude the cost and behavior of supplied callbacks, equality and state copying.

## Logical basis and limit

[Lean](../proof/lean/Splendida/Invariant.lean) proves the finite list rule equivalent to initial membership, local success and closure for all listed states. Induction then establishes local success along every finite path. If a list denotes exactly the reachable set, acceptance is equivalent to absence of reachable errors. For a concrete system, `transfer` requires initial correspondence, a local safety implication and coverage of **every** concrete transition. These are obligations for each application.

Consider a start that can stop safely or reach an error. Omitting the latter edge lets a two-state list pass. Replacing error by stop lets a three-state list pass. The [Lean examples](../proof/lean/tests/Invariant.lean) and [Rust controls](../tests/invariant.rs) exhibit this gap. A verdict about a submitted model cannot establish that the model includes the right edges.

### Which states can actually occur in the model?

A closed list may contain states that cannot be reached. Take an initial state 0 that stops, together with an isolated cycle 1 → 2 → 1. The list [0, 1, 2] passes. Removing any one entry makes it fail. Yet [0] alone is enough. Testing single omissions cannot establish minimality.

An optional Lean rule checks the discovery order. Begin with the initial state known. For each entry, check that it is already known, then mark its successors as known. By induction every entry is reachable. Combining this result with closure gives the equivalence in `exactReach`. Different orders of the same set can give different outcomes for this extra test. Duplicates are harmless. This additional proof concerns the submitted abstract relation. Feasibility on the underlying system is a separate question.

The theorems concern a mathematical checker. They do not verify the Rust compiler, this Rust implementation, a particular state abstraction or the hardware. See [the test record](../review/closure-results.md).
