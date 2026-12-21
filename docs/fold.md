# Checked representations of streaming programs

Splendida can construct and verify an **SF01** certificate for an [Emperor EF01 byte traversal](https://github.com/KirtusJ/Emperor/tree/c74235b18d626331f885e25042debe95b1532e07/languages/x86-64/fold). A receiver defines the desired transitions and chooses the ABI. Splendida looks for a byte encoding of the abstract states, then checks every input byte in every state. The standalone receiver handles data only. It never loads machine code.

For the alternate countdown frame and packed classifier, select [ER01](register.md). The EF01 commands below keep their original acceptance rules.

## Run the example

Use Rust with Cargo, a POSIX shell and the root of this repository. No third-party crates or Lean installation are required. Use byte-preserving redirection. On Windows the command name may end in `.exe`.

```sh
cargo build --release --locked --offline
d=examples/fold
tool=target/release/splendida-fold
"$tool" prove sysv "$d/crlf.ft01" "$d/mask-sysv.bin" > map.sf01 &&
"$tool" check sysv "$d/crlf.ft01" "$d/mask-sysv.bin" < map.sf01
cmp map.sf01 "$d/mask-sysv.sf01"
```

The result is the eight bytes `53 46 30 31 01 01 00 FF`. The last two say that states 0 and 1 are stored as bytes 0 and 255. [A different implementation](../examples/fold/pair-sysv.bin) stores them as 0 and 1. Both implement the same rule. [A third implementation](../examples/fold/lost-carry-sysv.bin) fails a single transition. Try it with the corresponding state map.

```sh
"$tool" check sysv "$d/crlf.ft01" "$d/lost-carry-sysv.bin" < "$d/pair-sysv.sf01"
```

The expected status is 1. In state 1 on byte 13 the correct next state is 1. The observed state is 0. Both emit zero. A check of only the immediate bit would miss the error in all 512 cells. On the three bytes `0D 0D 0A` the wrong state costs one event.

## The receiver's claim

An abstract state names a row. A byte selects one of its 256 columns. Every cell specifies a successor and an event bit. A representation `e` assigns one distinct byte to each state, with `e(0) = 0`. If the receiver's table says `(s, b) ↦ (t, v)`, the modeled program must say `(e(s), b) ↦ (e(t), v)`. This condition applies even to rows that cannot be reached from zero.

By induction on the input, starting in an agreed representation preserves the final representation and the sum of event bits. Splitting a stream threads the state and adds the partial counts. Each bit contributes at most one, so a call with a 32-bit unsigned length has a representable 32-bit count. Injectivity allows the receiver to recover a unique abstract state from the result. The input state must be a representative. The claim does not prescribe a meaning for another seed.

The [CRLF table](../examples/fold/crlf.ft01) records only whether the immediately preceding byte is a carriage return (13). A line feed (10) after such a byte contributes one. The next state is 1 exactly when the current byte is 13. An empty input preserves the seed. Thus the output counts adjacent CR LF pairs, including a boundary pair if the previous chunk ended in CR. It says nothing about validity of a text format.

## Wire formats

Numbers below are unsigned bytes. There are no strings, optional fields, offsets or padding. The files must end at the last specified byte.

| File | Layout | Limit |
| --- | --- | --- |
| Program | raw EF01 function body in the selected ABI | 154 bytes |
| Table | ASCII `FT01`, largest state number, then one row per state starting at 0 | 196,613 bytes |
| Representation | ASCII `SF01`, ABI (1 System V, 2 Windows), largest state number, then one representative per state starting at 0 | 262 bytes |

A table row consists of triples `(inclusive last byte, next state, event)`. The first interval begins at 0 and each following interval begins after the preceding one. Ends strictly increase to 255. Events must be 0 or 1, all next states must exist and adjacent runs in a row must differ in output. These conditions give one spelling per table. The largest possible table contains 65,536 runs.

## Construction and verification

[Search](../src/fold/search.rs) starts with byte 0 assigned to state 0. On each newly reached edge the observed successor forces a representation for its destination. A clash invalidates the proposed representation. If a state is never reached, search reports `Unreached`. An independently supplied full map may still pass. An unreachable state can also invalidate a submitted map.

[Checking](../src/fold/mod.rs) needs no search result except the candidate map. It rejects incorrect tags, counts, anchors or repeated representatives. The [table parser](../src/fold/table.rs) validates the full receiver policy. The [row evaluator](../src/fold/native.rs) checks the fixed traversal and register obligations and evaluates a complete row together. It takes at most 256 rows of 256 byte cases and 38 body rules per row. Search checks its answer again before emitting it. Only the verification path is necessary to rely on an untrusted producer's answer.

A map is a witness to test. It contains **no image digest, policy, identity, authority or record of a previous check**. A different program can legitimately share a map. Always verify the intended image and locally chosen table together. The Rust API returns a value that borrows those exact snapshots. The CLI result has no such lifetime binding. Do not later load a file based on its name.

## Command behavior

Pass `prove` or `check` followed by `sysv` or `windows`, the receiver's regular table file and the regular image file. Use local, stable snapshots. `prove` writes a candidate map to binary standard output. `check` reads one map from standard input and is silent on success. Input and output byte streams must not be terminals. Use a deadline for blocked file or pipe I/O.

| Status | Meaning |
| --- | --- |
| 0 | A map was constructed and rechecked, or the submitted one passed |
| 1 | Transition mismatch, representation conflict or incomplete search |
| 2 | Code, table or certificate outside the format or typing rules |
| 3 | Usage, binary terminal or caught I/O error |

Require successful completion. A failing attempt does not in general establish impossibility. When several inputs are wrong, diagnostics depend on which check ran first. Never interpret the process reply alone as proof.

## Reproduce and assess the boundary

```sh
cargo test --offline --locked --test fold
python3 -IBSO tests/fold_cli.py target/release/splendida-fold
```

[Tests](../tests/fold.rs) include a maximal table, a mismatch at its last cell, unreachable states, ambiguous runs, collisions, each one-byte edit of the example map and a changed receiver policy. The optional [kernel replay](../proof/lean/Streaming.md) checks actual image, table and representation bytes under the separate instruction model. The [Lean composition theorem](../proof/lean/Splendida/Fold.lean) takes pointwise agreement as a premise. The [adjacency theorem](../proof/lean/Splendida/Adjacent.lean) gives the independent meaning of the CRLF rule. The proofs do not establish that the Rust implementation refines Lean, that a particular CPU simulates the model, or that the host passes a valid slice. Verification under the model cannot grant permission to execute an unknown binary.
