# Sharing a network of one-byte transitions

[Standalone Rust check](../src/fold/circuit.rs) · [Counterexamples](../tests/circuit.rs) · [Lean argument](../proof/lean/Splendida/Circuit.lean) · [Lean tests](../proof/lean/tests/Circuit.lean)

Suppose a controller processes one external event, updates two banks of
registers and exposes a speaker setting. Multiple calls may compute the
same transition. Before sharing them, check the wiring as well as the
individual operations. A local proof for each operation cannot detect a
wire carrying the previous state where a one-bit pulse was required.

## Interface

The receiver chooses an ordered dictionary of canonical eight-state FT01
policies and a source graph. A call has a policy index, a seed and an input
selector. Each call consumes exactly one byte. A graph is a slice of calls
plus an ordered list of output selectors. This is a borrowed Rust interface.
There is no new native opcode or on-disk certificate format.

| Slot | Value |
|---|---|
| 0 | External byte 0 through 255, input only |
| 1 through 8 | Constants 0 through 7 |
| 9 through 8 + r | Previous register vector, entries 0 through 7 |
| 9 + r + 2i and the next slot | New state and pulse of zero-based call i |

Only earlier results may be read. The first r outputs become the next
register vector simultaneously, with remaining outputs in observation order.
The caller supplies in-range registers. The unrestricted event cannot be a
seed or direct output. No row can produce a value outside 0 through 7 and
the pulse occupies its own slot with value 0 or 1. The [grant rule](grant.md)
is a separate example of a behavioral requirement.

The checker bounds the dictionary to 1–64 policies, registers to 0–256,
calls to 0–4,096 and outputs to 1–512 including all register updates.
No heap, I/O or execution is required. The caller provides slices and
storage for the proposed P64 rows. One comparison covers at most 131,072
transition cells. Both graph checks and the routing check are linear in
the supplied calls and outputs.

## What the witness establishes

For each original call i a witness names one proposal call ρ(i).
Replace references to a previous pair by references to ρ of its producer,
preserving the lane. Literal, event and register selectors remain fixed.
The target call must have the same policy index and exactly those two
ordered selectors. Check the two topological orders independently, then
the entire output vector under that same substitution. Both graphs use
the same dictionary. Recompute each P64 table from the chosen FT01.
The proposal may have fewer calls and the map need not be injective.
The checker allows unused, well-formed target calls within the size bound.
It gives no minimality guarantee.

Induct on source call order. Previous pair equalities yield the same
argument values at the mapped call. Pointwise agreement for each policy
yields the same result pair. Matching projections give the same observations
and next registers. Induct on the event list for the full trace.
`Circuit.pairs_eq`, `step_eq` and `run_eq` formalize this implication. The
Lean types distinguish a legal seed from an arbitrary event and represent
the register prefix separately before projection.

`Circuit.cache_exact` treats a single deterministic gate. A cached pair
is usable when **both** prior inputs match, and only if the entry was
correct for this gate. Empty entries and misses evaluate the gate.
Changing the policy while retaining a cache would violate the premise.
The theorem does not establish cache lifetime in a particular runtime.

## Evidence and limits

Run `cargo test --offline --locked --test circuit` at the repository root.
The four-to-three example shares and reorders calls. The controls change
one selector, gate, output or witness at a time, flip the event lane in
all 4,096 table positions, and test bounds. A graph with an incorrect
connection can be well typed. Checking that graph against itself would
still miss the application error.

The [Emperor host](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64/fold/circuit)
also tests the fixed native leaf and a reference evaluator. The Rust
validator, packed row expansion, native code, caller, physical wiring,
time and absence of side channels are outside the abstract substitution
theorem. The receiver must bind the source to the intended instrument.

Common-subexpression elimination has an established treatment in
[CompCert's value numbering](https://compcert.org/doc/html/compcert.backend.CSE.html).
Here the graph is finite, acyclic and pure within each event. Reusing one
previous transition per gate is a much smaller case than general
[self-adjusting computation](https://arxiv.org/abs/1106.0478).
