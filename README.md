<picture>
  <source media="(prefers-color-scheme: dark)" srcset="design/dark.png">
  <source media="(prefers-color-scheme: light)" srcset="design/light.png">
  <img alt="Splendida" src="design/light.png" width="720">
</picture>

# Standalone proof assistance

A byte counter can get every immediate event right and still give a wrong answer. In the input `0D 0D 0A`, one implementation forgets the second carriage return. It reports zero pairs. The correct answer is one.

[Reproduce the lost carry](docs/fold.md#run-the-example) · [Find the shortest protection list](docs/contraction.md) · [Check an inequality](docs/order.md)

Splendida checks specific mathematical and machine-program claims against requirements chosen by the receiver. It works offline without Lean. A claim can have sound supplied evidence even when search cannot discover it.

- [Exact arithmetic](docs/order.md) covers bounded polynomial reasoning over integers and reals, with checked counterexamples and parallel batch replay. [Research examples](examples/order/README.md) include both successful searches and unresolved cases. See [batch costs and limits](review/order-fast.md).
- [First-fault detection](docs/first-fault.md) proves when a reader can skip the rest of a record without changing the count or final state. The [width model](docs/register-width.md) and [fenced replay](docs/fenced-replay.md) explain how much of the native image is covered.
- [Switching ER01 readers](docs/register-switch.md) proves state conversion and count preservation when the concrete encoding changes during a stream.
- [Changing a running counter](docs/retained.md) keeps checked code usable after staging, models calls during publication, and decides when a changed policy preserves the events already seen.
- [Four active columns](docs/four-columns.md) represent any 4 × 4 table of live or fault successors in one typed rule sequence. Each concrete image still needs validation.
- [Circuit substitution](docs/circuit.md) checks that sharing or reordering a transition preserves every connection and reported value. [Three-way service](docs/grant.md) shows how a scheduling guarantee can fail when demand is intermittent.
- [Packed registers](docs/packed-width.md) and [scatter images](docs/scatter-image.md) cover masked shifts, return words and exact writer branches under stated instruction semantics.
- [Word parity](docs/parity.md) binds a three-state counter to its policy and summarizes 64-byte blocks in portable Rust. The [word proof](proof/lean/Splendida/Parity.lean) checks the count and the outgoing state under explicit mask assumptions.
- [Event indexing](docs/scatter.md) checks a bounded write schedule against a previously verified byte counter. A separate rule determines when workers can recover the correct state from one preceding byte.

The first binary profile checks [Emperor x86-64](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64) unsigned predicates. It either constructs a proof under the profile's rules, finds the smallest input that contradicts the requirement, or reports that the source is outside the supported language.

[Binary interface](docs/interface.md) · [Proof method](docs/method.md) · [Optional Lean replay](proof/lean/README.md) · [Evidence and limits](review/results.md)

The [stream receiver](docs/fold.md) can find and verify a one-byte representation per state for a bounded native traversal. Its CRLF examples include two working implementations and a well-typed program that loses a pair across a boundary.

A separate [experimental library rule](docs/invariant.md) checks finite inductive invariants. An application supplies the state type and the possible steps. The [finite comparison](review/closure-results.md) covers all four-state systems with up to two successors per state. The rule is independent of the SP01 file format.

The experimental [two-convention rule](docs/threshold.md) compares complete Windows x64 and System V functions with a caller-selected predicate. It is a library interface. SP01 files retain their original System V interpretation.

The [additive fold check](docs/additive.md) determines when independent byte weights recover both the final state and count. A failing equation gives a one-byte witness.

The [three-symbol rechecker](docs/contraction.md#portable-three-symbol-check) checks a proposed reduction against the original bytes and the policy. Its result covers the event count and the outgoing state.

## Choose a claim

[Unsigned predicates](docs/threshold.md) · [Stateful byte streams](docs/fold.md) · [Register constants](docs/register.md) · [Immutable lookup](docs/packed.md) · [Grouped loops](docs/grouped.md) · [Cascade composition](docs/cascade.md) · [Event locations](docs/events.md) · [Minimum control](docs/states.md) · [Switching implementations](docs/stream.md) · [Exact state handoff](docs/handoff.md) · [Indexed replay](docs/indexed.md) · [Equality and separating inputs](docs/observation.md) · [Finite invariants](docs/invariant.md)

| Question | Evidence to request |
|---|---|
| Can a polynomial inequality be derived from these premises? | [A positive combination, a checked point or a refusal](docs/order.md) |
| Can separate workers recover one exact list of event indices? | [A state-at-cut criterion and a trace decomposition](docs/scatter.md) |
| Does a one-argument function return the intended Boolean? | [A bound and the original System V bytes](docs/interface.md), or [a register selected by the caller](docs/threshold.md) |
| Why was the claim refused? | [Literal kernel replay of a grammar exclusion, different convention or least disagreement](proof/lean/Threshold.md) |
| Will a streaming function preserve the specified state at every split? | [A state representation and an exact transition table](docs/fold.md) |
| Does a function agree with a transition table on every count starting at state zero? | [A relation or a separating word](docs/observation.md) |
| Does the read-only data match the intended policy and calling convention? | [Exact packed code, data and policy](docs/packed.md) |
| Does grouping consecutive reads preserve the accepted count and trace? | [Checked transfer between two loop schedules](docs/grouped.md) |
| Can two state machines share a compressed implementation? | [A checked quotient and the same native target](docs/cascade.md) |
| Can repeated replay use a smaller transition index? | [A checked 512-byte cache for small tables](docs/indexed.md) |
| Can a more detailed implementation resume a live stream? | [An exact destination or a pending set](docs/handoff.md) |
| Which byte triggered the requested event, even across input chunks? | [Checked locations and four-field reports](docs/events.md) |
| How much state must an exact counter retain even when it can inspect its total and position? | [A lower bound or an exact minimum](docs/states.md) |
| Does a predicate survive every listed transition? | [Finite closure and explicit state equality](docs/invariant.md) |

For example, two programs may always report the same count but use incompatible carry bytes. Count agreement is insufficient to replace one implementation in the middle of a stream. When the state matters, check the representation and require the same map or an explicit translation at the boundary.

## Build once

The Rust checking library uses `no_std` and requires no external packages. The default build needs no heap. The optional [shared feature](docs/retained.md#keeping-only-the-policies-still-in-use) holds reference-counted storage supplied by the host. Hosted tools use the standard library for I/O, arithmetic search, scheduling and reports. Lean is an optional route for selected mathematical models.

```sh
cargo build --offline --locked --release
cargo test --offline --locked
```

## Check a program

The example request contains the limit 10 and eight bytes of native source. This shell example requires binary redirection. The output must match the complete input, and the checker must exit successfully.

```sh
work=$(mktemp -d) || exit 2
./target/release/splendida < examples/ten.sp01 > "$work/answer" &&
cmp -- examples/ten.sp01 "$work/answer"
```

The operating application chooses the requirement independently. On Windows or in an editor, use [the desktop binding](https://github.com/KirtusJ/Emperor/tree/main/bindings/rust) or call the library directly. Checking does not assemble, load or execute the submitted program.

```rust
use splendida::sp01::{prove, Failure};

let bytes = [0x83,0xff,0x0b,0x19,0xc0,0xf7,0xd8,0xc3];
let proof = prove(10, &bytes).unwrap();
assert_eq!(proof.source(), &bytes);
assert_eq!(prove(11, &bytes).unwrap_err(),
           Failure::Mismatch { x: 11, actual: false, expected: true });
```

## What the result means

SP01 assumes the System V AMD64 register convention and a normal return. It covers six literal instruction shapes for one family of functions. The proof value borrows a particular immutable buffer and records the rule and bound. The requesting application decides what, if anything, to do next. A success response alone carries no authority outside that interaction.

The [optional Lean project](proof/lean/README.md) has its own implementation, a proof about that model and a separate path for kernel checking a concrete request. The standalone executable has no formal refinement proof to Lean. No general x86 verifier, hardware certification, sandbox or authorization to execute code is provided.

Kirtus Justus · [MIT license](LICENSE) · [Scarlett artwork](design/README.md) · [AI acknowledgements](ACKNOWLEDGEMENTS.md)
