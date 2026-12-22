# Shorten a byte stream without changing its count

[Standalone construction](../src/fold/runs.rs) · [Independent mathematical model](../proof/lean/Splendida/Runs.lean) · [Controls](../tests/runs.rs)

Start with an [FT01 table](fold.md). Choose protected bytes. Keep each protected byte and the **original first byte** of each nonempty run of other bytes. Discard the rest. For which choices does every finite input, starting in every state, yield exactly the same final state and total number of events?

## Try the CRLF policy

Run from the repository root using a POSIX shell.

```sh
cargo build --release --offline --locked --bin splendida-fold
tool=target/release/splendida-fold
t=examples/fold/crlf.ft01
"$tool" protect "$t" > protected.bytes &&
"$tool" contract "$t" < protected.bytes
od -An -tx1 protected.bytes
```

The minimum list contains just `0d` (CR). After CR the first other byte matters. LF produces an event, whereas an ordinary letter does not. Either way that first byte brings the state back to zero. A whole run without CR can therefore retain just its first byte. Replacing that byte by a fixed placeholder would lose information.

`protect` returns the sorted literal bytes, including an empty output on a successful zero-length list. Always check status. `contract` checks **sufficiency** of a proposed strictly increasing byte list. Supersets can pass. Status 0 means success, 1 returns a failing pair, 2 rejects malformed data, and 3 covers usage or I/O. No command loads the data as code. A consumer using this transformation on a different program must establish its agreement with this exact table.

## Why two bytes decide the general case

Write T(s,x) = (u,e) for the transition from state s on byte x. For any ordinary pair x,y, the machine must satisfy

```text
T(s,x) = (u,e)  implies  T(u,y) = (u,0).
```

Necessity follows by comparing x with xy. Sufficiency follows by induction. After every first ordinary symbol its successor is fixed silently by every other ordinary symbol, including itself. The event bit e may be one. The receiver collects the successors and retains one cause per state. It then checks only those rows for silent self-loops. A refusal records an initial state, both bytes, the intermediate state, the final state and the extra event. Compare the two traces directly.

## Choosing a minimum list

For each symbol x let I(x) be the image of its state transition and F(x) the states on which it is a silent self-loop. Always F(x) ⊆ I(x). The pair xx forces I(x) ⊆ F(x) whenever x is ordinary. The two orders xy and yx then force I(x) = I(y). Conversely any set of columns satisfying I(x) = F(x) and sharing that image meets the pair condition. Individual columns may have different values on entry to that image.

The constructor finds a largest class of eligible columns with equal images and protects its complement. Ties go to the class containing the lowest eligible byte. With no eligible column, protect every byte. The search stores two 256 by 256 bit matrices (16 KiB total, excluding other stack state) and compares at most 65,536 pairs of four-word sets. The smaller receiver can check the answer without trusting the minimizer. This optimizes the number of symbols, with no promise about frequencies, work saved or runtime.

## Blocks and proof boundary

Any mix of original and shortened segments works when processed in order with state passed across cuts. Restarting a run at a cut is safe. For a full 64-byte segment, bit i of M says byte i is protected. Select the set bits of `M | (M << 1) | 1` from low to high in a 64-bit word. The first byte is always kept. Every following byte is kept precisely when it or its predecessor was protected.

[The Lean model](../proof/lean/Splendida/Runs.lean) proves necessity and sufficiency, a decision rule over finite states, the image characterization, minimal cost given a least-cost class, composition at arbitrary cuts and the exact retention mask given accurate input bits. It does not verify Rust, instruction decoding, mask acquisition, performance or memory behavior. The [standalone API](../src/fold/runs.rs) checks actual segments against the rule or identity, without Lean.

The contract covers counts and final state. Other observations such as event offsets in the shortened input, elapsed time and the sequence of memory reads can change. Dropping the first byte, using a different alphabet midway through an unverified run or feeding shortened text to a validator requires its own argument.

## Portable three-symbol check

Use [Triplet](../src/fold/runs/triplet.rs) when exactly three bytes are protected. For instance, for a member-count policy, the bytes in ascending order are the quote, colon and backslash. Deriving the checker still checks the full policy law. It refuses an invalid protection list. A producer can choose its own implementation and hardware.

For each call, supply both the unchanged original slice and the producer's proposed slice. Equality passes. Otherwise the proposed slice must match the complete first-byte reduction, including its length and byte order. The receiver computes all 64 classifications independently. Within a call, the low bit of the keep mask is set by the **previous protected bit**, initially true. It is never determined by whether the previous byte was kept. Two adjacent ordinary words therefore contribute one byte to a continuous run. Two separate calls can retain a byte at each start. Pass the machine state between calls in either case.

Each octet uses little-endian lanes. XOR with a repeated symbol, clear each high bit before adding 127 per lane, and combine with the original XOR to exclude 128. Every sum fits in one lane. The exact zero flags matter here. An existence-only zero test can mark neighbours incorrectly. Compare [glibc's distinction between low and all zero flags](https://codebrowser.dev/glibc/glibc/sysdeps/generic/string-fza.h.html).

[Runs](../proof/lean/Splendida/Runs.lean) treats the carry between successive words given correct masks. [Octet](../proof/lean/Splendida/Octet.lean) proves the zero flags, the multiply-and-shift gather and the three-marker test for all eight byte positions. [Triplet.preserve](../proof/lean/Splendida/Triplet.lean) constructs a full 64-byte mask by concatenating eight gathered bytes in order, discharges the classification hypothesis and applies the carry proof to an arbitrary list of full blocks. For every initial state, the count and outgoing state agree provided the policy satisfies the first-byte law. Each block has exactly 64 bytes. The scalar tail and the adapter's choice between identity and reduction require separate reasoning about segment composition. No proof connects the complete Rust implementation or a compiled binary to these specifications. A successful check gives no execution permission for the producer. Memory safety and the stability of both supplied slices remain caller responsibilities.

## Reproduction

```sh
cargo test --offline --locked --release --test runs --test triplet -- --nocapture
python3 -IBSO tests/contraction.py "$tool"
```

The small family covers 256 two-state machines times four class selections. Of 1,024 decisions, 425 passed and 599 yielded a reproduced discrepancy. The positive cases included 107,950 whole-run comparisons. A second family covers all 65,536 two-state tables on four independently variable symbols, with all others forced to be protected. The independent control tries all 16 subsets for each machine. In 50,862 cases the optimum kept at least one and fewer than four variable symbols ordinary. None of these finite sweeps proves the general rule.
