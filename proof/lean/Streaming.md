# Optional kernel replay for streaming functions

## Build and run

Use Lean 4.19.0 with its standard library. No additional Lean packages are needed. Rebuild the trusted source in a clean checkout. Run the following commands in this directory with binary-safe redirection.

```sh
lake build Splendida.CheckedRun Splendida.LinePairs Splendida.Observation
lake env lean -s 64000 Splendida/Blocks.lean
d=../../examples/fold
lake env lean -s 64000 --run FoldReplay.lean sysv "$d/crlf.ft01" "$d/pair-sysv.bin" < "$d/pair-sysv.sf01" > result.bin
python3 -IBSO ../../tests/fold_kernel.py
python3 -IBSO ../../tests/observation_replay.py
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

In SF01 mode the driver accepts up to 154 program bytes, 1,024 table bytes, 16 states and 22 witness bytes. It sets a declaration checking budget. These are upper limits, not a guarantee that all smaller problems fit. Use a supervising process with resource limits for untrusted work. The formal statement is independent of these driver limits. The Rust checker supports up to 256 states.

## Count-only comparison and concrete disproof

Two explicit modes of the same driver request different statements. They never fall back to the representation rule. Build all the modules above. The [separate exercise](../../tests/observation_replay.py) checks the exact replies, including a positive SF01 control, rejections of evidence with the wrong meaning and the smaller replay envelope.

```sh
o=../../examples/observation
lake env lean -s 64000 --run FoldReplay.lean counts windows "$o/zeros.ft01" "$o/zeros.bin" < "$o/zeros.sc01" > counts.bin
```

| Argument before ABI | Evidence | Claim about the modeled traversal | Required status and receipt |
| --- | --- | --- | --- |
| omitted | SF01 | All receiver states have a distinct implementation | 0 and SR01 |
| `counts` | SC01 | Equal counts on all byte lists starting at zero, private state | 0 and SQ01 |
| `witness` | SD01 | Different counts on this word and equal counts on every proper prefix | 4 and SX01 |

The headers have the same field layout with different tags. Compare the complete reply with the requested snapshot and check status. Code 1 means no proof obtained, 2 a driver limit or framing problem and 3 usage or an I/O failure. Exceptional termination always fails the test. The latter two modes allow 40 or 37 evidence bytes respectively. The other input bounds are unchanged.

[Observation](Splendida/Observation.lean) checks the parsed SC01 relation on every related pair and every input byte. [Relation](Splendida/Relation.lean) gives its preservation theorem. This is a different evaluation strategy from the canonical class anchors in standalone Rust. For SD01, [Difference](Splendida/Difference.lean) uses induction on the concrete word. The theorem covers its proper prefixes. It makes no claim that another word could not be shorter. Both statements use the decoded step and the abstract input list. They do not assert that the final states can be exchanged, or repeat the SF01 driver's modeled memory-trace conclusion. See [the format and examples](../../docs/observation.md).

## Changing implementation between chunks

[Switch.lean](Splendida/Switch.lean) admits one piece using the existing representation decision. Each piece uses its own calling convention, program and injective map. The common decoded table fixes the abstract state type. Inverse lookup enumerates the states and finds the unique representative. For any finite list of such pieces, `same_run` proves equality of the decoded final state and exact total with a single pass over their concatenated input. The empty list and empty pieces are included. The separate [block scanner test](tests/Switch.lean) carries over the sharper count bound and exhibits an incorrect raw handoff.

```sh
lake build Splendida.Switch Splendida.Blocks
lake env lean tests/Switch.lean
```

This theorem uses the abstract instruction semantics. The separate cursor result supplies bounds for an individual representable slice. Input provenance, which slices the application supplies, native dispatch and the [Rust callback implementation](../../docs/stream.md) remain outside the composition proof.

## Trust boundary

The main theorem's axiom report lists propositional extensionality, classical choice and quotient soundness. It does not require native evaluation as an axiom. The optional replay trusts the Lean kernel, trusted imported declarations and local runtime, the path from input bytes to literal expression and the status and output path. It supplies no formal refinement of the Rust implementation.

The x86 encodings and effects are defined by a small model. Live lanes are modeled as bytes. This theorem leaves extension and result packing as assumptions. The [register width layer](../../docs/register-width.md) derives both in the decoded width model, using explicit 32-bit writes, low-byte effects and 64-bit packing operations. It still assumes the calling convention and the interpretation of each decoded operation and loop envelope. The data trace excludes instruction fetch and the return-address read. Nothing here validates an operating system, a processor, a loader, transient behavior or arbitrary code outside EF01.
