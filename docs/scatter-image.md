# EW01 image replay in Lean

[Scatter receiver](scatter.md) · [Lean model](../proof/lean/Splendida/ScatterImage.lean) · [Fixture tests](../proof/lean/tests/ScatterImage.lean)

The receiver checks an EF01 counting function before admitting the EW01
function that writes event positions. `ScatterImage.sound` connects a
separate Lean check of these literal images to the decoded register model,
the receiver's transition table and the mathematical output buffer.

## Reproduce

Use Lean 4.19.0. From the Splendida root, run

```sh
cd proof/lean
lake build Splendida.ScatterImage
lake env lean -DwarningAsError=true -s 64000 tests/ScatterImage.lean
```

The test compares its four literals with the binary files in
[examples/scatter](../examples/scatter). This file comparison uses Lean IO.
The kernel checks the full `gzip_receipt` theorem over the literals with
`decide +kernel`. The theorem does not depend on a file read or an external
verdict. No image is executed.

## What binds the images

`ScatterImage.check a source table cert image` takes the ABI, EF01, FT01,
SF01 and EW01 in that order. It uses the existing
[representation check](../proof/lean/Splendida/Representation.lean) for
all states and bytes, including unreachable states. There is no additional
file format.

`recover` walks EF01 instruction boundaries and proposes a split immediately
before the event ADD. `Binds` checks both decoded halves, the complete
source frame and the assembled typed program. This matters when a body
overwrites the event register after the ADD.

| Event register | Original ADD | Inserted TEST |
|---|---|---|
| R8D | `44 01 c0` | `45 85 c0` |
| R10D | `44 01 d0` | `45 85 d2` |
| R11D | `44 01 d8` | `45 85 db` |

For a body of B bytes, `literal_length` proves that the EW01 image occupies
B + 131 bytes under System V and B + 128 under Windows. The three extra
bytes pass the frame pointer from RDI to RCX. The `layout` check requires
the whole literal through both returns,
including the load and store fences, and enforces the 245-byte limit.
`placed` separately resolves each signed displacement from the submitted
bytes relative to the address following its field. The `unique` theorem
proves that a source and ABI admit at most one EW01 image.

The [System V example](../examples/scatter/gzip-sysv.ew01) has a 25-byte
body and a 156-byte image. All offsets below are zero-based.

| Branch starts | Destination | Condition |
|---|---|---|
| 15 | 21 | Count first when length exceeds capacity |
| 38 | 115 | Finish an empty pass |
| 72, 77, 82 | 91 | Skip the store for count-only mode, no event or a full buffer, then perform the original ADD |
| 109 | 44 | Repeat at the fenced input load |
| 118, 122 | 148 | Finish a writing pass or a zero-event count |
| 127 | 142 | Report shortage |
| 136 | 21 | Retry with output enabled |

## What follows in the model

* `at_add` proves that the sampled lane is exactly the Boolean event's
  weight. `gate32` uses the [register-width proof](../proof/lean/Splendida/RegisterWidth.lean)
  to recover the full TEST operand for arbitrary scratch bits. EAX still
  holds the count on entry to this byte.
* `slot_bound` executes the preceding bytes in that register model. If the
  whole output fits, each event targets the slot indexed by the number of
  earlier events. Its four bytes fit within the relative buffer extent.
  The stored value is the input index, which can differ from that slot.
* `dispatch_exact` covers an immediate writing pass, a count-only pass
  with zero events, shortage and a retry from the original seed. It uses
  [the guarded writer](../proof/lean/Splendida/Slots.lean) and
  [the prefix replacement theorem](../proof/lean/Splendida/Write.lean).
* For input length and capacity below 2³², `Outcome` specifies the whole
  returned word and every final slot. Success returns the encoded final
  state times 2³² plus the count, writes strictly increasing u32 positions
  and preserves the old suffix. Shortage returns 2⁶³ plus the needed count
  and preserves the entire buffer.

## Assumptions and exclusions

The instruction effects, control conditions and correspondence between
the literal template and the modeled schedule remain premises. In
particular, the inserted tests, branches, fences and store must preserve
the live EF01 registers as modeled. This is a decoded model with explicit
branch-target checks. It does not derive x86 semantics from bytes or prove
the Rust reader equivalent to Lean.

The caller remains responsible for the selected ABI, a valid immutable
32-byte frame and input, a non-null aligned exclusive output pointer,
nonwrapping disjoint ranges, code identity and normal execution and return.
The list model and relative byte extents do not establish pointer validity,
fault recovery, concurrent publication, speculative behavior or timing.
A successful check grants no permission to execute supplied code.
