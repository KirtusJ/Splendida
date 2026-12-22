# Kernel replay for P32F, P64F and GB01F

[Packed counters](packed.md) · [Grouped counters](grouped.md) · [Lean setup](../proof/lean/README.md)

Select the profile and ABI before checking the bytes. The fenced profiles require
the exact LFENCE encoding `0f ae e8` where a guarded load begins. The profiles
without fences keep their original command lines and literal images.

## Replay all 18 images

From the Splendida root, use Lean 4.19.0 and a shell with binary pipes.

```sh
set -eu
cargo build --release --offline --locked
(
  cd proof/lean
  lake build Splendida.GroupedProof
  lake env lean -DwarningAsError=true -s 64000 tests/Fenced.lean
)
b=target/release
python3 -IBSO proof/lean/tests/fenced_replay.py "$b/splendida-packed" "$b/splendida-grouped"
```

The [process test](../proof/lean/tests/fenced_replay.py) constructs fixtures
from the existing [packed](../examples/packed) and [grouped](../examples/grouped)
images. It resolves the original signed displacements, inserts the barriers
and relocates branch fields and destinations separately. It tests the Rust
receivers, then compares the kernel receipts byte for byte. The input policy
is [mail.ft01](../examples/states/mail.ft01). No instruction image is executed.

To compare an independent emitter and both structural checkers, append
`--emperor "$EMPEROR_BIN/emperor-packed" "$EMPEROR_BIN/emperor-grouped"`
to the Python command. The two optional paths must point to tools supporting
the fenced profiles.

## Replay a single pair

This example uses a P64F base and a four-byte Windows group. Set
`EMPEROR_BIN` to the directory containing the two optional emitters, or
supply the two code files separately. The same table bytes serve both layouts.

```sh
set -eu
out=$(mktemp -d)
t="$PWD/examples/states/mail.ft01"
b=target/release
"$EMPEROR_BIN/emperor-packed" emit p64f windows > "$out/base"
"$EMPEROR_BIN/emperor-grouped" emit --fenced windows 4 > "$out/group"
"$b/splendida-packed" derive p64 < "$t" > "$out/rows"
"$b/splendida-packed" check p64f windows "$t" "$out/base" < "$out/rows"
"$b/splendida-grouped" --fenced windows 4 "$t" "$out/group" < "$out/rows"
(
  cd proof/lean
  lake env lean -s 64000 --run PackedReplay.lean p64f windows "$t" "$out/base" \
    < "$out/rows" > "$out/base.sk01"
  lake env lean -s 64000 --run GroupReplay.lean -- --fenced windows 4 \
    < "$out/group" > "$out/pair.gx01"
)
```

The first `--` stops Lean's option parser. The second argument, `--fenced`,
selects GB01F in the driver. For P32F, derive `p32` and replay `p32f`. A
P32F receipt cannot serve as the base of a grouped transfer.

Require a zero exit status and compare every output byte in the same
interaction. The existing [SK01](packed.md#independent-proof-route) and
[GX01](grouped.md#kernel-route) formats include the literal images. Each
kernel application also takes the selected fence flag. Check that the entire
P64F image and ABI in the pair match the packed receipt. A GX01 pair alone
carries no evidence about any policy or row data. A saved transcript can be
copied or edited.

[PackedReplay](../proof/lean/PackedReplay.lean) limits the policy to 1,024
bytes, requires 1,024 or 2,048 row bytes and bounds fenced code at 69 bytes.
[GroupReplay](../proof/lean/GroupReplay.lean) takes one digit from 2 through
8 and bounds fenced code at 234 bytes. Unfenced code limits remain 66 and
228 bytes. The Rust policy limit is 6,149 bytes.

## What the kernel checks

| Profile | Image bytes, System V / Windows | Signed jumps from the end of each branch |
|---|---|---|
| P32F | 69 / 68 | +44 to return, −35 to the fence |
| P64F | 66 / 65 | +41 to return, −32 to the fence |
| GB01F | 18k + 90 / 18k + 89 | ±(18k + 19) for the block, ±28 for the remainder |

[Packed.replay](../proof/lean/Splendida/PackedProof.lean) checks a literal
image, the parsed FT01 policy and all serialized rows. Its claim gives
the final state, count, packed result, input trace and table read bounds under
the existing memory and seed premises. [Grouped.transferFor](../proof/lean/Splendida/GroupedProof.lean)
checks both images, the width and the schedule. Use `Grouped.apply_transferFor`
with the first component of a matching `Packed.Receipt` to recover the grouped
claim. `Grouped.soundFor` also handles direct policy and data checking.

The [load plan](../proof/lean/Splendida/LoadPlan.lean) resolves signed
little-endian displacements from the image bytes and records loop-head
offsets before each batch of reads. The proof that removes this log recovers
the complete scalar position, including the address trace. For a 32-bit
length n, `Packed.guarded_run` gives n visits to the fenced head.
`Grouped.guarded_run` gives n divided by k full-block visits, rounded down,
followed by n modulo k residual visits. Each visited offset starts with
LFENCE and the first input load. The remaining loads within a full block
share the same length guard. Empty input visits neither head.

The [direct tests](../proof/lean/tests/Fenced.lean) check signed offsets,
including the 163-byte span at k = 8, and altered loop targets with both
barriers still present. They also reject a plain P64 base or a P32F base for
a GB01F transfer.

## Assumptions

The model treats LFENCE as preserving the architectural data state. Mapping
the literal instructions to their modeled effects, including the ABI, readable
immutable memory, code identity at execution and suitable CPU features
(including BMI2 for GB01F), remains a premise. The Rust and Lean recognizers
are tested against the same bytes. There is no proof equating those two
implementations. The results establish no speculative execution, timing or
cache isolation guarantee.
