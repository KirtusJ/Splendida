# Publishing a replacement during a call

[Publication.lean](Splendida/Publication.lean) models one stream sharing a
replaceable slot. Every body in the slot implements the same decoded receiver
policy. The question is whether a publication can change a stream's answer
when the current call finishes on an older generation.

Run these commands from `proof/lean` with Lean 4.19.0.

```sh
lake build Splendida.Publication Splendida.LinePairs
lake env lean -DwarningAsError=true -s 64000 tests/Publication.lean
lake env lean -DwarningAsError=true -s 64000 tests/LivePairs.lean
```

[LivePairs](tests/LivePairs.lean) checks a second pair of concrete Windows
ER01 implementations. The first represents a pending CR by `01` and the
second by `ff`. Its `any_split` theorem covers every pair of fitting chunks,
including an empty side. The test checks a well-typed wrong program and a
raw-state handoff which loses the pair. The companion host compares the
policy, maps, programs and sample chunks with these literals byte for byte.

## The interleaving that matters

The [test](tests/Publication.lean) checks two Windows images with the existing
EF01 and ER01 parsers. Both implement the [CRLF policy](Splendida/LinePairs.lean).
Their instruction bodies come from the pair and mask examples. The second
uses an ER01 envelope. Lean treats the images as data.

1. A call pins generation 0 and reads a carriage return. Its program returns
   byte `1` for the pending carriage return.
2. A writer publishes generation 1 before the call commits. Its map represents
   the same state by `255`. A second writer still expecting 0 loses.
3. The first call decodes `1` using the pinned map. The next call encodes the
   logical state as `255`, reads a line feed and counts a pair across the cut.

`wrong_decoder` checks the failure if the first call instead reads the new
map at completion. The lookup returns `none`. `wrong_certificate` checks that
the replacement with the old map fails admission. The full `crossings` trace
commits four chunks tagged 0, 1, 1 and 1, including an empty chunk, and ends
at generation 2 with four bytes consumed and two pairs counted.

## What the theorems establish

| Result | Guarantee in the model |
| --- | --- |
| `install`, `refused`, `stale`, `exhausted` | A prepared candidate installs only at the expected generation with room to increment. All other attempts leave the slot unchanged. |
| `no_aba`, `late_writer`, `active_after` | Only updates affect the slot. After a winner, the old generation cannot match again, even if its image is reinstalled. |
| `during`, `commit_after` | Any number of updates may occur between pin and commit. A fitting call commits once under the pinned generation and leaves the latest slot intact. |
| `finish_eq`, `same_run` | For every finite schedule prefix, state, byte offset and count match one pass over the concatenation of committed chunks, with the same initial state and prior counters. |
| `erase_updates` | Deleting every update preserves pending input, committed chunk boundaries, state, offset and count. This comparison ignores generation tags. |
| `Tests.adjacent` | Starting idle at offset and count zero, every schedule for this policy counts adjacent CRLF pairs in the committed input. |

The generation is in `Fin 2⁶⁴`. Offsets and counts use exact naturals with
checks before commit. A chunk must have fewer than 2³² bytes, and the new
offset and total must each be below 2⁶⁴. The prefix invariant starts with
`total ≤ offset < 2⁶⁴`. At most one event per byte means room for the offset
also suffices for the count. A failed bound check or abort releases the
pending call without committing anything. A second pin on a busy stream
leaves that stream alone.

## Scope

`ofEF` and `ofER` extract the step, encoding and agreement check from
[Switch](Splendida/Switch.lean) and [RegisterSwitch](Splendida/RegisterSwitch.lean).
The proof uses [Fold](Splendida/Fold.lean) and the pinned inverse lookup.
The log is a mathematical observation of successful commits.

Each trace projects the publication order and one stream's events. The model
assumes atomic comparison and replacement, atomic snapshots, immutable pinned
code and maps that remain live through completion, stable inputs and serial
access to each stream. It assumes the slots already have the intended common
policy. Changing policy requires a separate argument. The proof does not
verify native execution, a loader, memory reclamation, lock implementation,
Rust refinement, scheduling fairness or progress.
