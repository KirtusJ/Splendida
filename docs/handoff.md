# Changing a scanner without replaying the file

A scanner that keeps less state can predict every future event and still lack the information needed to restore a more detailed scanner. Splendida supports a switch when **every possible current state agrees on the destination**. While the answer is ambiguous, the caller can continue feeding bytes. No arbitrary representative is chosen.

[Standalone transfer](../src/handoff.rs) · [Replayed stream](../src/fold/stream/transfer.rs) · [Framing application](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64/fold/applications/frames) · [Mathematical model](../proof/lean/Splendida/Handoff.lean)

## A case where an immediate answer would be wrong

In an offline sample log, let a zero byte issue an alarm. Record a separate diagnostic latch, set by a value at most four and cleared by one at least eight. All other samples preserve the latch. Two histories, `[4,6]` and `[8,6]`, give the same length, alarm history, last sample and coarse state. They leave opposite latch settings. No extension consisting only of sixes removes the uncertainty. A four or an eight resolves it immediately. The sequences `[4,8,6]` and `[8,4,6]` have the same multiset and different final states. Preserve byte order and pass the unconsumed tail on.

The [offline test](../tests/handoff.rs) uses a 2-state and a 3-state table. There is no actuator. If all the caller ever needs is the alarm bit, the equivalence already suffices for that observation. A displayed latch needs the stronger state claim.

## Two interfaces

Both [FC01 maps](cascade.md) must have identical left, clear and raised table bytes, including any unused mode. They can differ in the number, names, encoding and meaning of their destination classes. Never compare states by byte value across programs.

| Input available to the caller | Operation | Guarantee |
|---|---|---|
| An abstract class or a supplied native seed | `handoff::begin` or `from_native` | Conditional on that state. `Ready::encode` checks all input policies, the target and the entire map against the selected binding. |
| A replayed prefix | `Stream::transfer` | Preserve the actual progress of a stream checked from reset. Requires a source quotient and a bound destination. |
| A set of alternatives | `Pending::advance` or `Waiting::advance` | Track every possible destination. Count one event per positive byte even when many candidates agree. Stop at the first singleton and return the unused tail. |
| A replay-backed landing | `Landing::open` | Continue from the exact target class with the checked offset and count. Future native results must still pass replay. |

A replay-backed switch looks like this in Rust. Keep the original snapshot if external reads may need retrying.

```rust
use splendida::{
    cascade::{Bound, Quotient},
    fold::stream::{Failure, Request, Stream, Transfer, Waiting},
};
use std::ops::ControlFlow::{self, Break, Continue};

fn switch<'t>(
    stream: &Stream<'_>, source_map: &Quotient<'_>,
    destination: &'t Bound<'t>, bytes: &[u8],
    report: impl FnOnce(Request<'_>) -> Option<u64>,
) -> Result<ControlFlow<Waiting<'t>, Stream<'t>>, Failure> {
    let phase = stream.transfer(source_map, destination)?;
    let (decision, unread) = match phase {
        Transfer::Ready(_) => (phase, bytes),
        Transfer::Pending(q) => q.advance(q.offset(), bytes)?,
    };
    match decision {
        Transfer::Ready(landing) => {
            let mut next = landing.open()?;
            next.check(destination.native(), next.offset(), unread, report)?;
            Ok(Continue(next))
        }
        Transfer::Pending(q) => Ok(Break(q)),
    }
}
```

Here `Continue` contains the new replayed stream. `Break` returns the unresolved state for the next input chunk. The application supplies the native callback. The library provides no implicit persistence. No caller-selected raw state can construct a [replayed stream](stream.md). A mere report log cannot call `transfer`. The pending variant has no `open`. The original snapshot remains usable after a failed update. The types deliberately expose the decision, following the principle behind [TypeScript discriminated unions](https://www.typescriptlang.org/docs/handbook/2/narrowing.html#discriminated-unions). The Rust receiver checks the actual bytes. A type declaration alone cannot do that.

## Criterion and scope

Let C be the common product, f and g the checked maps to machines A and B. Suppose A is in state s. Initialize the set of B states to

```text
P(ε)  = { g(p) | f(p) = s }
P(wx) = { next_B(q,x) | q in P(w) }
```

The invariant is that P(w) contains **exactly** the destination states obtained by running the initial possibilities on w. At the empty word this is the defining equation. For the induction step, the checked map commutes with each byte. All candidates emit the same next bit because each has a product witness and the A state evolves deterministically from s. Two possible distinct destination classes preclude a single exact answer. A singleton remains a singleton under every suffix.

This criterion is relative to the **whole class**. It may include product pairs unreachable from reset. Extra facts such as a known empty history, elapsed length or a retained prefix could justify an earlier answer. The basic interface ignores those facts even when the stream happens to know an offset. The landing identifies the destination class at the switch point. It cannot recover which discarded history occurred. The input is passive. The caller cannot append an artificial synchronizing byte to force a result.

The standalone implementation keeps a 256-bit set. Each incoming byte requires one table step per current candidate. The cardinality never grows. Table parsing is bounded and occurs once per advance. Delay can be infinite. This is suitable for occasional changes. The normal reader has no ongoing need to maintain two simultaneous traversals.

[State identification for transducers](https://www-verimag.imag.fr/TR/TR-2005-5.pdf) distinguishes identification of the initial and final states. [Hyperscan stream expansion](https://intel.github.io/hyperscan/dev-reference/api_files.html) expects the database used to open the stream. Here the shared product and verified maps provide a specific compatibility condition across different machines. There is no support for arbitrary schema evolution, stream persistence, concurrent updates, provenance or exactly-once delivery.

## What was tested

The [small-machine suite](../tests/handoff.rs) enumerates 729 two-letter transition functions on three states, all five partitions and every five-bit input on compatible starting classes. The event bit in this enumeration is the low bit of the input. An independent vector of starts checks 136,512 cases. Separate examples cover crossing partitions, a chain with 256 candidates, the unused mode, zero-length chunks and a latch that stays unresolved for 10,000 bytes. The [native example](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64/fold/applications/frames) changes calling convention across the switch and includes an independent chunk oracle.

```sh
cargo test --offline --locked --test handoff -- --nocapture
cargo test --offline --locked --doc
```

## Optional kernel replay

[Handoff](../proof/lean/Splendida/Handoff.lean) proves the invariant, event agreement and resumption. [Landing](../proof/lean/Splendida/Landing.lean) proves that a finite list algorithm reports the earliest exact prefix or rules out every prefix of the supplied input. Duplicate entries do not change that algorithm's decision. [Migration](../proof/lean/Splendida/Migration.lean) connects two ER01 calls through the common product with separate buffers and calling conventions. The count includes the bytes read while waiting. The joint result applies in both directions, conditional on a unique destination. It does not derive a bound on waiting time.

Start from the Splendida root with `FRAMES` pointing at the Emperor example including its `detail` directory. Use the pinned Lean toolchain and trusted sources.

```sh
(cd proof/lean && lake build Splendida.MigrationSession && lake env lean -s 64000 --run tests/Migration.lean)
python3 -IBSO tests/migration_replay.py "$FRAMES"
```

The [driver](../proof/lean/MigrationReplay.lean) accepts two file paths to native VC01 inputs, limited to 4,394 bytes each under the [existing bounds](cascade.md). It ignores the origin of either object. In a fresh environment it rechecks the four literal claims, both copies of the three common tables and their equality. Status 0 must accompany exactly ASCII `VH01` followed by both complete input records in order. Each VC01 header supplies seven length fields. Reject trailing bytes and require local replay on the intended inputs. Status 1 means incompatible or unproved, 2 malformed or outside the envelope, 3 invocation or I/O error. Treat any other result as inconclusive.

On Windows x86-64 with Lean 4.19.0 the first combined replay reached the work limit during row eight of the second program. The earlier single-program ceiling covered only one set of obligations on the thread. The joint driver now allows 100 million internal [heartbeats](https://github.com/leanprover/lean4/blob/v4.19.0/src/kernel/environment.cpp#L254-L270), twice the single-program limit. Kernel checking stays enabled. A timeout is inconclusive. Two subsequent reciprocal runs each returned exactly 955 bytes, taking 121.29 and 119.72 seconds. These are one-time local proof checks, separate from the cost of advancing a stream.

The nine direct negative cases include a change to the second copy of a source table after the individual proofs. The first join design relied on the driver's early comparison for this case. The current joint theorem binds each copy separately and requires equality inside the kernel. Eleven additional negative requests exercise the process boundary.

The [kernel tests](../proof/lean/tests/Migration.lean) deliberately omit the quick filter. The [process tests](../tests/migration_replay.py) check the full reply and require an empty reply on refusals. The axioms in the joint proof include propositional extensionality, classical choice and quotient soundness. The argument covers the decoded instruction model. A list algorithm proved in Lean and a bitset tested in Rust are separate evidence. A full refinement theorem connecting them, a proof of the physical processor and a safe general loader remain outside this result.
