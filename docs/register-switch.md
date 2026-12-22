# Changing an ER01 implementation during a stream

The caller has checked two readers against one transition table. One
stores logical state 2 as byte `03` (Huddle’s `frames`) and the other
as `02` (`frames.old`). Passing the
old byte directly can continue in a different state. A zero-to-zero
example alone cannot test the conversion.

[Lean rule](../proof/lean/Splendida/RegisterSwitch.lean) · [Single-reader argument](../proof/lean/Splendida/RegisterProof.lean) · [EF01 model](../proof/lean/Splendida/Switch.lean)

## Contract

1. The receiver fixes the decoded table, including all event bits. An
   equal number of states or a matching display name is insufficient.
2. For each piece require the specified ABI, exact image, accepted
   representation and agreement for every state and input byte.
   `accepts` identifies this admission condition with the modeled ER01
   checker on a successfully decoded table.
3. At a serialized boundary recover the logical state with the **old**
   injective map. Reject an unmapped byte. Encode with the **new** map.
   `transfer_encoded` proves the conversion for every valid old state.
   This is a rule for valid running state. It cannot detect a switch to
   another valid byte caused by unrelated corruption.
4. Keep counts separate from state. `same_run` proves equality with the
   table on the concatenation of all chunks, with the caller's initial
   count added modulo 2³². This includes empty chunks and repeat switches.

## A bound for repeated files

Huddle supplies a concrete budget. At most 32,768 bytes per file and
99,999 total repetitions allow at most 3,276,767,232 bytes. Each
transition emits at most once. With an initial count of zero,
`exact_count` recovers the mathematical total under this budget.
Every prefix satisfies the same bound. For 32,768 bytes, the largest
uniform repeat cap implied by one event per byte alone is 131,071.
An always-emitting policy would reach 2³² at 131,072 repetitions.

The theorem assumes that the chunk sequence respects the byte budget.
Callers must also account for real pointers, representable call lengths
and immutable code and data. The model does not prove disk integrity,
scheduling, equivalence of an operating system's map derivation to SF01,
or correctness of an interrupt handler. It adds no requirement to
install Lean to use the standalone Rust receivers.

From `proof/lean` run `lake build Splendida.RegisterSwitch`.
