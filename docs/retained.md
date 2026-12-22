# Changing a running counter

Suppose a scanner pauses immediately after a carriage return. The old program represents that pending state by byte `01`. Its replacement uses `ff`. Copying the first byte directly to the new program can lose the next CRLF pair. Both implementations can be correct on their own.

Splendida answers three separate questions.

| Question | Evidence | Limit |
| --- | --- | --- |
| Do these bytes implement my policy? | [Retained agreement](../src/fold/retained.rs) checks every state and byte, including unreachable states. | The receiver must supply the intended policy. |
| Can a call finish on a retired implementation? | [Publication](../proof/lean/Publication.md) proves agreement for schedules of pinned calls and updates under one policy. | The host must keep the selected bytes and map immutable and alive. |
| Can I change the policy after seeing data? | [History](../src/fold/stream/history.rs) checks the observed transitions. [PrefixChange](../proof/lean/PrefixChange.md) proves the trace and continuation rule. | Some safe changes need more information than a function on old states can represent. |

## Switching implementations

Use `Retained::check(profile, abi, image, table, certificate)` when the image and certificate are temporary. The result owns a bounded copy of the checked bytes and logical-to-native state map. It borrows the original validated table. It cannot be imported from a serialized verdict.

`bind` takes a fresh view of the candidate execution bytes. It compares the entire image including length, profile and ABI. A different policy or map requires a fresh check. The result borrows the actual bytes presented. Equal contents do not give authority to execute an address. A host using a native binding must separately enforce identity, lifetime, permissions, calling convention and the input range.

Start a replayed stream with `Stream::from_retained`. Each successful chunk decodes its concrete successor using **that call’s** map and stores the logical state. The next call encodes that logical state in the selected implementation. The callback must supply a result for exactly the request issued. A missing callback result, invalid report, wrong offset or failed replay leaves the prior prefix available. `replay_call` also checks isolated observations from a specified logical seed. It cannot manufacture a stream from a claimed checkpoint. The cheaper `Reports` type has no conversion to a replayed stream or history.

## Changing a rule

Use `History::from_retained` from the start when later edits may change future events. For example, a log viewer can flag either a low-battery transition while unplugged or the first entry into the joint condition *low and unplugged*. A reading that became low while on external power can precede either policy. If the cable has already been unplugged while low, changing the rule would assign a new event to an earlier position.

`History::check` keeps the offset, count, logical state and a set of traversed pairs (state before the input, input byte). A full set takes 8 KiB, independent of the number of chunks. It can reveal which bytes occurred in a state. It stores neither the input order nor the original file. The temporary working copy lets a failed call leave every bit unchanged. Plan for both copies and the tables on the caller’s stack.

At a chunk boundary, `history.retarget(&destination)` builds a partial function from old to new logical states. Starting with reset mapped to reset, it visits the recorded edges in breadth-first order. Each edge forces a target state for its old successor and requires the same event bit. Multiple old states may agree on one target. An unobserved transition may differ.

- A successful result owns the projected observation set, so a later change checks the entire accepted history. Previous code and old policy storage may retire when their other users finish.
- `Event` reports a disagreement on an observed edge. Its location in graph traversal order need not be the earliest mismatch in the file.
- `Split` means that one old state would have to represent more than one target state. A richer ledger or replay from the original data might still work.
- `InvalidModel` includes disconnected records. The receiver assumes faithful recording and cannot detect every omitted observation.

Only the returned history carries the new policy. The source remains usable. The application owns the decision to adopt, postpone, restart or retain the old stream. A result for one subscriber cannot authorize another subscriber with a different prefix.

## Keeping only the policies still in use

The borrowed interfaces work when the caller can keep each policy alive. For an
open-ended sequence of new requirements, use the optional `shared` feature on
targets with pointer-width atomics and an allocator. It uses immutable
[`Arc`](https://doc.rust-lang.org/alloc/sync/struct.Arc.html) buffers supplied
by the host. The default build still needs neither allocation nor threading.

* [SharedCode](../src/fold/retained.rs) retains the exact image, state map,
  profile, ABI and policy after checking every step.
* [SharedData](../src/fold/stream/resident.rs) checks the dense representation
  and retains the two allocations. Neither type can be made from a saved verdict.
* [Journal](../src/fold/stream/history/journal.rs) starts at reset on either
  representation. It holds a policy reference, the accepted progress and the
  observed edges. Each operation rebuilds a temporary history view from these
  private fields, including a fresh policy parse. This costs work even for
  empty input. It avoids a self-reference and any extension of a borrow.

An implementation change can cross from code to data or back. The same
projection rule applies. Replace the journal only after a successful projection.
The new journal has no reference to the previous policy. A host may still need
to pin a retired version while other readers finish. The checker has no
knowledge of thread scheduling, mapping lifetimes, deadlines or memory budgets.

Run `cargo test --offline --locked --release --features shared --test shared`.
The [tests](../tests/shared.rs) simulate return words. They include all 7,776
five-step combinations of three input bytes and a stay-or-switch decision,
copy-on-write mutations, last-reference release and failure atomicity. They
make no native calls.

## Using data without executable pages

When a precompiled worker can interpret the table directly, [Resident](../src/fold/stream/resident.rs) checks a dense representation against the same receiver policy. Supply exactly 256 cells per logical state as immutable `u16` values. Bits 8 through 15 hold the next state, bit zero holds the event, and the remaining seven bits must be clear. The check covers every cell, even in unreachable rows. This route contains no target-specific code.

`History::from_resident`, `check_resident` and `retarget_resident` use the same replay, commit and migration logic as the program-backed path. The dense scanner produces a candidate count and state. A separate scan over the canonical policy checks them before committing progress. A history may move in either direction between data and checked programs. A data claim never grants native execution authority. [Differential tests](../tests/resident.rs) cover both directions and the full 65,536-cell domain.

## Reproduction and assurance

```sh
cargo test --offline --locked --test retained --test history --test resident
cargo test --offline --locked --lib never_discard_a_disconnected_row
```

[Retained tests](../tests/retained.rs) exercise altered bytes, scratch-buffer retirement, wrong maps and bad results. [History tests](../tests/history.rs) include every possible graph bit, a direct short-trace oracle, repeated changes, split refusals and equal totals with events at different positions. The separate [native host](https://github.com/KirtusJ/Emperor/tree/02bb3493e8135bbe7bac626854a9eb257b3e748d/languages/x86-64/fold/live) exercises actual replacements. This library never loads a native program.

The [Lean examples](../proof/lean/tests/LivePairs.lean) decode concrete Windows images. The mathematical models assume a faithful prefix and atomic snapshot operations. They do not prove the Rust implementation refines the models or the CPU executes the modeled instructions. Runtime replay checks the reported count and endpoint. Agreement of modeled event positions follows from the transition argument, without observing an internal hardware event log.
