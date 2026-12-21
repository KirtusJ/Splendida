# Independent Lean route

The optional [event-index proof](Splendida/Seams.lean) covers the ordered write trace, capacity bound, and reconstruction at arbitrary cuts. Run `lake build Splendida.Seams` here to build its prerequisites and inspect the printed axiom dependencies. This argument is separate from the standalone [polynomial receiver](../../docs/order.md), which needs no Lean installation.

For typed byte streams use the [EF01 and SF01 replay](Streaming.md). For either argument register, including proof of refusals, use [literal threshold judgments](Threshold.md). The instructions below cover SP01.

The [four-argument counter replay](../../docs/packed.md) couples literal code to an independently selected policy and a separately supplied lookup array. [Grouped replay](../../docs/grouped.md#kernel-route) transfers this claim to a bounded block under the same P64 policy. [Event selection](../../docs/events.md) reuses the packed claim to locate one triggering byte.

The [composition replay](../../docs/cascade.md) proves the product of two scanners agrees with a submitted table, then joins that same table to a register program. Its [memory comparison](../../review/rows.md) covers both direct and row-by-row kernel reductions.

The [indexed replay](../../docs/indexed.md) proves preservation of the count and final state for small classified byte tables. Its example compares a literal 550-byte fixture with the standalone Rust test.

The [handoff replay](../../docs/handoff.md) checks two separate native policies against the same product. The list-based landing proof covers the earliest exact destination under class information alone.

For lower bounds on the number of retained control states, see [SL01 and the feedback theorem](../../docs/states.md). The literal replay of a lower bound is independent of any native instruction check.

For the separate finite-state rule see [Invariant.lean](Splendida/Invariant.lean) and [its tests](../../review/closure-results.md). The SP01 replay described here does not use that rule.

This optional project uses Lean 4.19.0. It lives outside the standalone build. Use a trusted checkout and freshly built dependencies. From this directory run

```sh
lake build
lake env lean tests/Claims.lean
lake env lean --run Replay.lean < ../../examples/ten.sp01 > answer.bin &&
cmp -- ../../examples/ten.sp01 answer.bin
```

Use an unused output path. The [tests](../../tests/fixture.py) use binary pipes on Windows and Linux.

## Three levels of evidence

1. [Bytes.lean](Splendida/Bytes.lean) defines the six literal encodings and a full decoder. `exactBytes` proves exact re-encoding in both directions. [Machine.lean](Splendida/Machine.lean) defines register operations, return and a projection of preserved state. `fullResult` derives the exclusive cutoff for every incoming accumulator and input. `firstDifference` proves minimal disagreement. `returnsIff` proves necessity and sufficiency.
2. [Splendida.lean](Splendida.lean) proves `acceptedIff` for an arbitrary byte list. `explains` characterizes the diagnostic and `unsupported` excludes the grammar. [Main.lean](Main.lean) compiles the function for fast evaluation. Running a compiled function depends on the compiler and runtime.
3. [Replay.lean](Replay.lean) takes a **particular binary request** and builds a closed theorem in memory. It supplies literal byte arguments to the equivalence, discharging the acceptance premise by reflexivity. The kernel must reduce the decision on those bytes for the application to type-check. It calls [Environment.addDeclCore](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Environment.lean) with checking enabled and no asynchronous declaration path. It never elaborates source text supplied by the sender.

Kernel replay returns 0 and echoes the complete request only on success. Check both the status and exact bytes. A nonzero status always means **no proof obtained**. Status 2 rejects framing or unsupported code before proof construction. Status 1 means a supported request did not yield the required kernel judgement. It supplies no numerical counterexample. Status 3 covers arguments, terminal streams and caught I/O or environment errors. Treat any other failure, partial response or mismatched echo as inconclusive. An echo on its own can be copied without running a checker. The theorem resides in the temporary environment. An echoed packet carries no portable proof. The verifier relies on the trusted Lean installation, imported declarations, the reader that constructs the literal term and the output path. The model's code-to-instruction correspondence is stipulated. The kernel cannot validate a processor, the separately written Rust implementation or the native executable.

[Claims.lean](tests/Claims.lean) includes closed examples and prints the axioms of the main results. On the tested toolchain `acceptedIff` and `explains` use `propext`, `Classical.choice` and `Quot.sound`. `unsupported` uses `propext` and `Quot.sound`. No admission or native decision axiom is required.

For batch comparison only, `lake build sweep` builds [Sweep.lean](Sweep.lean). It consumes disposable records from a local test generator. It is outside the assistant's input contract. See [reproduction](../../review/results.md).
