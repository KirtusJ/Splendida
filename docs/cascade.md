# Composing two byte scanners

A decoder often needs to tell a second machine something about the **current** input. In a byte-stuffed file, for instance, the length counter needs to know whether the present byte was escaped. Splendida can build a single table for both machines and check a proposed simplification on every pair of input states, including those never reached on an ordinary run.

[Receiver](../src/cascade.rs) · [Desktop proposer](../src/bin/splendida-cascade.rs) · [Example files](../examples/cascade/) · [Lean definitions](../proof/lean/Splendida/Cascade.lean) · [Proof resource measurements](../review/rows.md)

## Try the example

Use Rust, Cargo and a shell with byte-preserving redirects. Run from the Splendida root. The commands use no third-party crates.

```sh
set -eu
cargo build --locked --offline --release
op=target/release/splendida-cascade
d=examples/cascade
out=$(mktemp -d)
set -- "$d/escape.ft01" "$d/clear.ft01" "$d/raised.ft01"
"$op" table "$@" > "$out/span.ft01"
cmp "$out/span.ft01" "$d/spans.ft01"
"$op" prove "$@" > "$out/map.fc01"
"$op" check "$@" "$d/spans.ft01" < "$out/map.fc01"
```

The table in the last command is selected independently. Comparing a freshly synthesized table with itself would say little about the intended policy. Here the target is the 110-byte [Emperor frame policy](https://github.com/KirtusJ/Emperor/blob/8712018476b393b8dfe05c8568a0936dce0879b8/languages/x86-64/fold/applications/frames/spans.ft01), constructed before the proposer.

Given three canonical [FT01 tables](fold.md), let the left table be A and the right modes be B₀ and B₁. At pair (i,j) and byte x compute

1. (u,b) = A(i,x).
2. (v,e) = `B_b(j,x)`.
3. Report e and continue from (u,v).

Both machines see x once. The bit b selects a rule **before** the right machine steps. There is no look-ahead, silent transition, final output, independent cursor for the second machine, or arbitrary user callback.

### What the frame example counts

With the [RFC 1662 assumptions and restrictions](https://github.com/KirtusJ/Emperor/blob/8712018476b393b8dfe05c8568a0936dce0879b8/languages/x86-64/fold/applications/frames/REQUIREMENT.md), the left machine outputs the old pending-escape bit, then sets it precisely on an unescaped `7D`. The right machine counts decoded length up to four after synchronization. In clear mode an escape consumes no data byte. In raised mode a nonflag always contributes one. A flag resets length in either mode and contributes a completion only in clear mode after at least four decoded bytes. A checksum is never evaluated.

The labels below are the bytes of the map after the header. Columns refer to the **old** right state.

| Pending | Unsynchronized | 0 | 1 | 2 | 3 | 4 or more |
|---|---:|---:|---:|---:|---:|---:|
| No | 0 | 1 | 2 | 3 | 4 | 5 |
| Yes | 0 | 6 | 7 | 8 | 9 | 9 |

Having no preceding flag makes the pending bit immaterial to this counter. In pending mode three and four decoded bytes have the same future. The next flag aborts, while any other byte brings either case to length four or more. These are **two losses of information**. They are safe for predicting this output from any pair. The original state pair cannot in general be recovered. The [handoff rule](handoff.md) can still recover the current destination after more input. The [ten-state lower bound](https://github.com/KirtusJ/Emperor/tree/8712018476b393b8dfe05c8568a0936dce0879b8/languages/x86-64/fold/applications/frames) is a separate SL01 argument.

## What a checked map establishes

FC01 begins with ASCII `FC01`, then three unsigned bytes m−1, n−1 and k−1. They give the counts of left states, right states and target states. Both right tables must have exactly n rows. Require 1 ≤ m·n ≤ 256. Exactly m·n bytes follow in left-major order, f(i,j) at index i·n+j, each less than k. No padding.

The receiver requires f(0,0)=0 and coverage of every target row. For every i, j and x the target step from f(i,j) must produce e and state f(u,v). An induction on bytes preserves the mapped state and the entire event sequence. Coverage is a format choice. Transition commutation is required for this exact map claim. Equal counts by themselves can hold under a weaker relation.

The checker has no allocation or file access. It makes at most 65,536 transition comparisons plus table parsing and map checks. Its result borrows the five exact inputs. The Rust `bind` method accepts a [checked native representation](fold.md) only for the identical target table. It can encode a pair for native input. `unique_pair` reports a pair only for a represented seed with exactly one preimage over the full domain. `pairs` enumerates all possibilities for a target class. These functions provide no authority to run a supplied image.

The optional desktop search partitions the product by its previous labels and each byte's output and successor label. It uses first-occurrence numbering. Every strict iteration increases the number of classes, and the final comparison detects stabilization. It does not prune unreachable pairs. Search allocates memory and may do much more work than checking. A successful check certifies the submitted map, **not** optimality or correctness of the search program. See [AutomataLib on partition refinement](https://learnlib.de/automatalib/maven-site/0.9.0/apidocs/net/automatalib/util/automata/minimizer/paigetarjan/PaigeTarjanMinimization.html) for a standard comparison. [Ragel](https://www.colm.net/open-source/ragel/) supports much richer event actions. Here the finite interface allows complete checking and explicit links to a machine body.

The CLI reads regular files and binary pipes. Success is 0. A disagreement, missing class or wrong reset gives 1. A rejected table, capacity or certificate gives 2. Usage and I/O errors give 3. Treat any other status as a failed run. The `table` and `prove` commands write raw bytes. A successful `check` is silent.

## Independent kernel replay

Use the pinned Lean toolchain and trusted sources. Specify the directory of the [reviewed x86-64 images and state maps](https://github.com/KirtusJ/Emperor/tree/8712018476b393b8dfe05c8568a0936dce0879b8/languages/x86-64/fold/applications/frames) via `FRAMES` to test the joint claim.

```sh
(cd proof/lean && lake build Splendida.RowSession && lake env lean -s 64000 --run tests/Rows.lean)
python3 -IBSO tests/cascade_replay.py "$op" --observe target/release/splendida-observe --kernel --frames "$FRAMES"
```

Omit `--frames "$FRAMES"` for the standalone circuit. Omit `--kernel` as well to test only the Rust tools. The [driver](../proof/lean/CascadeReplay.lean) accepts four FT01 paths (A, B₀, B₁, target), optionally followed by `sysv` or `windows`, the ER01 image path and the corresponding SF01 path. It reads FC01 from standard input. Each table is limited to 1,024 bytes and 16 states, the product to 16 pairs, FC01 to 23 bytes, the image to 234 bytes and SF01 to 22 bytes.

The success reply is ASCII `VC01`, one tag byte (0 for the circuit, 1 System V, 2 Windows), seven little-endian unsigned 16-bit lengths, then the seven byte slices in order A, B₀, B₁, target, FC01, image, SF01. The last two are empty for the circuit. Require zero status and exact agreement including EOF. No reply is independently trusted. Re-run with a local toolchain. A negative response can also mean insufficient proof resources.

The kernel proves the [cascade claim](../proof/lean/Splendida/Cascade.lean) and optionally joins the [ER01 claim](register.md) at **the same decoded target**. The [joined statement](../proof/lean/Splendida/CascadeBridge.lean) entails the represented successor class, count, packed result and ordered input trace for arbitrary initial pairs and a readable range under the decoded model. Its standard axioms include propositional extensionality, quotient soundness and, for traversal, classical choice. No claim covers the full processor, toolchain, Rust-to-Lean refinement or external interpretation of a policy.
