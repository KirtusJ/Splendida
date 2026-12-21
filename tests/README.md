# Independent threshold fixtures

Each row of `cases.tsv` supplies the entire hex string and the caller's decimal
inclusive u32 limit. Interpret hex as data. Never execute the candidate.

- `accept` means EAX equals the indicator of EDI <= limit for all u32 inputs.
- `mismatch` is in the language. The last three fields give the least failing
  input, predicted arithmetic result and required result. Another valid
  counterexample also suffices unless the checker promises the least one.
- `outside` means the exact stream is outside the language. Dashes mark fields
  without a required value. Unsupported code merits no semantic verdict.

## Arithmetic check

Let m be the unsigned 32-bit value of the immediate after sign extension for
83 or little-endian decoding for 81. Adding x, the 32-bit complement of m,
and one gives a wide sum. A missing carry out of bit 31 means borrow. If the
low 32 bits are zero the operands are equal. SETB uses borrow, SETBE uses borrow or equality.
The initial XOR clears the other EAX bits. SBB cancels the old EAX and
leaves minus the borrow modulo 2^32. NEG returns that borrow as 0 or 1.

The two answers can change only at m, m + 1 and limit + 1. Checking 0 and
those in-range boundaries covers each constant interval. Keep boundary
arithmetic wide so 2^32 stays outside the domain.

## Why some near misses matter

These examples explain the exclusions without requiring a general decoder.

| Case | Initial values for limit 10 | EAX | Required |
|---|---|---:|---:|
| signed-le | EDI = 4294967295 | 1 | 0 |
| rdi | RDI = 4294967296, so EDI = 0 | 0 | 1 |
| di | EDI = 65536 | 1 | 0 |
| dirty-eax | EDI = 0, EAX = 256 | 257 | 1 |
| negative | EDI = 0 | 4294967295 | 1 |
| wrong-reg | EDI = 11, ESI = 0 | 1 | 0 |

Other XOR and SBB opcodes, an extra XOR, and a trailing NOP can preserve
the answer. The literal grammar excludes all four.

## Exact evidence replay

Use `replay.tsv` only for evidence that claims to identify an exact input.
Produce fresh evidence for the source row. Check that unchanged evidence
against the target bytes and independently supplied target limit. Expect
the listed result for reuse of the evidence. The last two targets each
pass fresh checking, so they distinguish exact binding from equivalence.
A checker without saved evidence can use `cases.tsv` alone.
