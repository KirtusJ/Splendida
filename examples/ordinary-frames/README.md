# Two checked counters for ordinary frames

A byte carries a rack size in the high nibble and a pin count in the low nibble. A new frame requires rack 10. A strike completes it. Any other first delivery requires a second byte with exactly the remaining rack. Pinfall must be within the rack. A stream is accepted at a frame boundary, including the empty stream. This exercise covers ordinary frames only. It omits tenth-frame fills, scoring and device state.

The recognizer needs a boundary, ten pending racks and a permanent rejection state. Each of two policies keeps the boundary at 0, a pending rack `r` at `1 + r mod k` and rejection at 7. Use moduli 3 and 4. Two racks in 1 through 10 agreeing modulo both must be equal. Both counters emit on completion. A false rack report can fool either alone. On the first invalid byte at least one counter falls silent forever. Its count is frozen while the other cannot decrease. Their minimum therefore counts complete frames before the error. Whole acceptance requires both final states zero. Never take per-chunk minima and sum them. Preserve both states and both totals across chunks.

[Frames.lean](Frames.lean) proves a 12-state lower bound for a total deterministic recognizer with a final acceptance predicate. Its byte representation uses `Fin 256`. [RackPair.lean](RackPair.lean) proves a general minimum-count rule. [Ordinary.lean](Ordinary.lean) parses the actual FT01 literals and checks the required step equations against a `UInt8` parser. It proves both observations for every finite input. The two parser formulations are separate. No equivalence proof between them is assumed.

[Mod3.lean](Mod3.lean) and [Mod4.lean](Mod4.lean) independently replay the SysV P64F bytes, policies and packed rows. The finite kernel receipts concern modeled execution. The caller, loader, CPU and compiled host remain trusted. [The Emperor case](https://github.com/KirtusJ/Emperor/tree/research/ordinary-frames/examples/ordinary-frames) supplies the policies and host test. This is a research example outside the default build.

From this directory in a POSIX shell with the pinned Lean 4.19.0 installation, run

```sh
set -eu
here=$PWD
cd ../../proof/lean
lake build Splendida
out=$(mktemp -d)
cd "$here"
export LEAN_PATH="$out:$here/../../proof/lean/.lake/build/lib/lean"
lean -DwarningAsError=true -o "$out/RackPair.olean" RackPair.lean
for f in Frames.lean Ordinary.lean Mod3.lean Mod4.lean; do lean -DwarningAsError=true "$f"; done
```
