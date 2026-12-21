# Optional kernel replay for streaming functions

## Build and run

Use Lean 4.19.0 with its standard library. No additional Lean packages are needed. Rebuild the trusted source in a clean checkout. Run the following commands in this directory with binary-safe redirection.

```sh
lake build Splendida.CheckedRun Splendida.LinePairs
d=../../examples/fold
lake env lean -s 64000 --run FoldReplay.lean sysv "$d/crlf.ft01" "$d/pair-sysv.bin" < "$d/pair-sysv.sf01" > result.bin
python3 -IBSO ../../tests/fold_kernel.py
```

The [test](../../tests/fold_kernel.py) verifies every returned byte, all four positive examples, two lost-carry controls and adverse ABI, witness, size and policy cases. It also checks the named application's literal table against the file. This is an optional route. [The Rust proof assistant](../../docs/fold.md) runs independently.

## Which statement is checked

The inputs are a selected ABI, a raw function, a receiver's FT01 table and an SF01 representation. The kernel checks a declaration of [CheckedRun.Claim](Splendida/CheckedRun.lean) on those particular values. It quantifies over all finite initial states in the table, memory contents and input lengths satisfying the modeled range condition. Under the stated assumptions, all the following facts concern the same decoded program and the same input.

1. The two ABI-specific envelopes, branch displacements and full typed body are checked by [Traverse](Splendida/Traverse.lean). Each iteration has exactly one event addition of zero or one. An arbitrary initial byte in the scratch lane affects neither the event nor the persistent byte. [Register](Splendida/Register.lean) proves these facts by preserving a relation between pairs of typed runs.
2. [Representation](Splendida/Representation.lean) parses both binary formats, checks the anchor and injectivity, and covers every state and every input byte. The [fold proof](Splendida/Fold.lean) lifts one-step agreement to lists of any length and gives the rule for splitting an input. Search does not enter this proof.
3. [Cursor](Splendida/Cursor.lean) gives the traversal an explicit index, count, fuel, memory and data-address trace. Length is taken modulo 2³². For a valid non-wrapping slice, the execution terminates after exactly that many data loads, in order. Its count and state equal the receiver's calculation with the chosen representation. The packed value yields that count in the low 32 bits and the state in the following eight, with higher bits zero.
4. [LinePairs](Splendida/LinePairs.lean) identifies the example's literal FT01 table with [the adjacent-pair specification](Splendida/Adjacent.lean). It proves the count from an idle start for **every** program and map that pass that table's decision procedure. This additional interpretation does not follow for an arbitrary table.

## Replay and resource limits

The [driver](FoldReplay.lean) takes `sysv` or `windows`, a table path and an image path. It reads the representation on standard input. Supply stable local files and bounded pipes. It constructs a closed proof term without elaborating any text from the three inputs. A preliminary computed result can refuse a request. Success requires the Lean kernel to reduce the check on the literal inputs in order to validate the premise of `CheckedRun.sound`. The driver uses [Lean's checked declaration path](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Environment.lean) in a temporary environment.

| Status | Meaning |
| --- | --- |
| 0 | Kernel accepted the declaration and the driver wrote the input snapshots |
| 1 | No theorem obtained, including an unsupported decision or kernel refusal |
| 2 | Outside the driver's bounded replay domain |
| 3 | Usage, binary terminal or caught system error |

After status 0, compare the binary reply with the intended inputs. The frame is ASCII `SR01`, the ABI byte (1 System V or 2 Windows), one image-length byte, a little-endian two-byte table length, one witness-length byte, then the exact image, table and witness in that order. An echo can be imitated. The reply carries no proof on its own. Treat every other outcome, including timeout or truncation, as no proof obtained.

The driver accepts up to 154 program bytes, 1,024 table bytes, 16 states and 22 witness bytes. It sets a declaration checking budget. These are upper limits, not a guarantee that all smaller problems fit. Use a supervising process with resource limits for untrusted work. The formal statement is independent of these driver limits. The Rust checker supports up to 256 states.

## Trust boundary

The main theorem's axiom report lists propositional extensionality, classical choice and quotient soundness. It does not require native evaluation as an axiom. The optional replay trusts the Lean kernel, trusted imported declarations and local runtime, the path from input bytes to literal expression and the status and output path. It supplies no formal refinement of the Rust implementation.

The x86 encodings and effects are defined by a small model. Live lanes are modeled as bytes. The extension of live byte values to 64-bit registers, the ABI, correspondence of the envelope to its modeled traversal, and the shift and OR implementation of packing remain assumptions. The data trace excludes instruction fetch and the return-address read. Nothing here validates an operating system, a processor, a loader, transient behavior or arbitrary code outside EF01.
