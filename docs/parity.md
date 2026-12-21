# Checking a count by prefix parity

[Standalone rule](../src/fold/parity.rs) · [Word theorem](../proof/lean/Splendida/Parity.lean) · [Adverse cases](../tests/parity.rs)

A counter of separators outside quoted spans needs the phase at the start of its input. Suppose the previous block ended inside a span with an escape pending. A quote followed by a colon leaves the scan inside and adds zero. Forgetting the pending escape leaves it outside and adds one.

## Standalone use

Select three distinct bytes. The binding checks all 768 transitions of an [FT01 table](fold.md). Outside a span a toggle enters and a marker emits. Inside, a toggle exits and an escape arms the next byte. With an escape pending, any byte returns to the inside state without emitting. All other steps are silent and keep their state.

```rust
use splendida::fold::parity::{Error, Rule};

fn count(policy: &[u8], bytes: &[u8]) -> Result<(u8, usize), Error> {
    let rule = Rule::bind(policy, 34, 58, 92)?;
    rule.run(0, bytes)
}
```

Reuse the rule on subsequent chunks, passing the state forward. States 0, 1 and 2 denote outside, inside and pending respectively. Empty input preserves all three. Sum the counts across chunks with checked arithmetic. The result says nothing about document syntax. This operation needs no allocator, Lean installation or new wire format.

The portable Rust path assembles eight bytes at a time in little-endian order. After XOR with a repeated byte, a zero-lane test produces one flag per match. Clearing the high bit before adding 127 bounds each lane sum by 254. Including the original high bit separates 128 from zero. Multiplication gathers the flags into one byte. Compare [glibc’s first-match and all-match masks](https://codebrowser.dev/glibc/glibc/sysdeps/generic/string-fza.h.html). Blocks with any escape and incomplete tails use scalar steps.

## Word theorem

For a block without an escape, Q marks toggles and C marks candidate events, lowest bit first. Clear the low bit of both when an escape is pending. For shifts d of 1, 2, 4, 8, 16 and 32, update `Q = Q XOR (Q << d)` in a 64-bit word. XOR the result with the broadcast start phase. A set bit now means inside. Count the set bits of C outside that phase. The last active phase becomes the next state.

The [inverse theorem](../proof/lean/Splendida/Parity.lean) recovers the original toggle word by taking the adjacent XOR difference before broadcasting. Shift stages commute and two equal stages make a stage of twice the distance. At distance 64 the shift vanishes. This gives the prefix recurrence, including the boundary between bits 31 and 32.

`Parity.exact` proves agreement of **state and count** with a scalar step for length 0 through 64. A separate first-lane premise admits an incoming state outside the two stable states. Later lanes must implement the toggle and event relation from both stable states. The caller supplies the correspondence between masks, bytes and steps. The mathematical count sums active bits. Machine popcount, flag assembly and compiler lowering remain implementation obligations. [Run contraction](contraction.md) instead reasons about retaining a subsequence.

An initial trial with the Lean 4.19 bit-vector decision tactic introduced `Lean.ofReduceBool` on the inverse identity, outside the [library policy](../proof/lean/README.md). The current proof uses direct algebra.

## Checks

Run `cargo test --locked --offline --lib fold::parity` and `cargo test --locked --offline --test parity`. The tests exercise all 256 gather patterns per byte, every alternative value at each lane and all 768 single-event substitutions in one policy. Five choices of roles are compared with an FT01 table walk for three seeds and every prefix of nine deterministic 259-byte sequences each. A separate test checks all 129 cuts of a sequence with a quote at lane 31, a colon at lane 32 and an escape at lane 63. These tests share the table parser.
