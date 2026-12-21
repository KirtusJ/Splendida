# Event locations and cumulative reports

[Standalone replay](../src/events.rs) · [Policy format](fold.md) · [Position theorem](../proof/lean/Splendida/Select.lean) · [Native model](../proof/lean/Splendida/PackedSelect.lean) · [Partition theorem](../proof/lean/Splendida/Events.lean)

A count alone cannot answer a request to find a record boundary. Under a fixed FT01 policy the event at ordinal `k`, counted from zero, has a unique byte position if it occurs. The position is relative to the original bytes. A policy that emits on the last byte of a delimiter points to that byte.

For example, the event map for `a NUL b NUL` is `0 1 0 1`. The count after the second and third bytes is one. Searching for the first count **at least** one returns the wrong delimiter for ordinal one. Search for the first count **greater than** one. The second delimiter is at offset three.

## Verify one submitted stream

Use the standalone library for a receiver that owns the policy and observes the actual chunks. It works for all FT01 tables, independent of a machine layout. The policy below marks each NUL byte.

```rust
use splendida::{events::{Audit, Observation}, fold::Table};

let t = Table::parse(b"FT01\0\0\0\x01\xff\0\0").unwrap();
let mut a = Audit::start(&t, 1);
let first = Observation { length: 3, count: 1, state: 0, offset: None };
a.verify(b"a\0b", first).unwrap();
let last = Observation { length: 4, count: 2, state: 0, offset: Some(3) };
assert!(a.verify(&[0], Observation { offset: Some(1), ..last }).is_err());
assert_eq!(a.accepted(), first);
a.verify(&[0], last).unwrap();
assert_eq!(a.accepted(), last);
```

The verifier starts in state zero, compares all four cumulative fields at each boundary and refuses overlong prefixes. A rejected chunk leaves its previous observation intact. The next attempt must supply the chunk again. The checker makes one sequential pass directly through the run-length policy. It has no dependency on the packed data, program, emitter or index algorithm. The policy parser and its interpretation remain trusted by the Rust route. Different policies can agree on tested bytes. Even a complete match gives no authority to switch policies.

**Scope.** The receiver chooses the ordering, bytes, policy, ordinal and end of stream. An absent result before EOF concerns only the current prefix. Correct output does not prove input provenance or authorization. Replay alone cannot verify other inputs or make arbitrary code safe to execute.

## What the proofs establish

Let P(i) be the number of events on the first i bytes from the given seed. Every transition contributes zero or one.

* `Select.crosses` characterizes a present result j by P(j) = k and P(j+1) = k+1. `Select.absent` characterizes a missing result by P(n) ≤ k. All counts in those statements are natural numbers. The implementation never needs to increment the ordinal.
* `Select.correct` uses only a range reader returning a state and count. Probe the left floor(n/2) bytes. If that count exceeds k, recurse left with the original state. Otherwise subtract the count, adopt the left block's output state and recurse right. For n ≤ 2ᵈ a successful query uses at most d+1 probes and at most n total input bytes across them. The worst recursive subproblem has length ceil(n/2). The bound includes rereads, excludes row accesses and says nothing about cache misses.
* `Packed.select_from_claim` takes the existing [packed claim](packed.md), runs the modeled countdown, decodes the actual modeled return word and discharges the range reader premise. The result holds for every permitted initial state and immutable memory assignment fitting the addresses. The input length is below 2³². The proof is shared by P32, P64 and both ABIs.
* `Events.join_correct` relates a local lookup and the previous report to the answer for the whole prefix. `Events.sequential` proves that comparing each incoming event against the running count yields the same result. `Events.verify_iff` covers the accept and refusal outcomes for the mathematical model.

A streaming client can count each chunk once and run the position query only in the chunk containing the desired event. Its total input work is the ordinary scan plus at most one extra chunk, before any independent replay. Indexed [rank and select](https://vigna.di.unimi.it/ftp/papers/Broadword.pdf) can be preferable for many queries. This method needs no stored bit vector.

## Reproduce

```sh
cargo test --locked --offline --test events
cargo test --locked --offline --lib events
cargo test --locked --offline --doc
cd proof/lean
lake build Splendida.PackedSelect Splendida.Events
```

The [standalone tests](../tests/events.rs) compare every eight-bit pattern with direct position arithmetic across all nine split points and seven ordinals. They check 161,280 altered reports for refusal and rollback. A separate boundary test constructs an internal prefix of length 2⁶⁴−2. These are tests of executable Rust. Neither a test nor the generic Lean proof establishes a refinement from the Rust verifier, the compiler or the physical processor to the model. The optional kernel accepts a literal SK01 claim through [the existing driver](../proof/lean/PackedReplay.lean). The event theorems use that proposition without extending the receipt format.
