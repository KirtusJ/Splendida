# Assessment of the finite rule

The [plan](closure-plan.md) distinguishes checking a finite list, searching for one, and transferring a result to software. The [rule](../docs/invariant.md) handles local error, successful termination, and one or two successors. An abstract state can encode more than a program counter.

## Exhaustive finite comparison

[The test](../tests/invariant.rs) assigns one of 22 outcomes independently to each of four labeled states. These are an error, a valid stop, four single targets and sixteen ordered pairs including repeats. For each of the 234,256 tables it tries all four initial states and all sixteen subsets, one ordering per subset. It also tests search with capacity four.

The comparison uses bit masks and a transitive closure by intermediate vertices. The implementation under test only looks up immediate successors during checking and uses a first-discovery queue in search. They share the same enumeration, Rust compiler, machine and definition of the problem. This is a finite comparison with a second algorithm, without statistical sampling.

| Observation | Count |
|---|---:|
| Searches | 937,024 |
| Accepted lists | 1,770,300 |
| Rejected lists | 13,222,084 |
| Disagreements | 0 |

There is a separate count of valid cases. For a subset of size k choose any of its k states as the start. Each listed state may stop or have one or two targets in the subset. Each unlisted state has all 22 choices. Summing `choose(4,k) × k × (1 + k + k²)^k × 22^(4-k)` for k from 1 to 4 gives the acceptance count. Agreement on the total alone would not rule out cancelling errors.

Additional cases exercise duplicates, insufficient storage, a cycle with an exit, an unbounded chain observed up to capacity and changes to the supplied model. The explicit missing branch control fails under the complete rule and passes under a deficient one.

## Replay

From the checkout with Rust and a linker, run the following.

```sh
cargo test --offline --locked --release --test invariant -- --nocapture
cargo test --offline --locked
cargo clippy --offline --locked --all-targets -- -D warnings
```

The optional mathematical replay uses the toolchain selected by `proof/lean/lean-toolchain`.

```sh
cd proof/lean
lake build Splendida.Invariant
lake env lean tests/Invariant.lean
```

Local checks used Rust 1.100.1 on Windows and Lean 4.19.0. The five reported Lean theorems, including `exactReach`, reported `propext` and `Quot.sound`. No external mathematical library is needed. The library also compiled for `x86_64-unknown-none`. Compilation for that target is distinct from booting a system.

The [extra examples](../proof/lean/tests/Invariant.lean) distinguish a disconnected cycle, an exact list in the wrong order and a list with duplicate entries. The discovery-order check remains in the optional replay. The standalone Rust checker still accepts arbitrary finite inductive invariants and makes no claim that all entries are reachable.

The agreement claim is supported within the enumerated domain. The unrestricted transfer claim is false without the simulation hypotheses. The relative value of a common checker over application-specific checks remains an open engineering question.
