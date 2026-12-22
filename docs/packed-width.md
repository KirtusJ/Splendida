# Packed register widths

[P32 and P64](packed.md) · [GB01](grouped.md) · [Lean proof](../proof/lean/Splendida/PackedWidth.lean) · [Controls](../proof/lean/tests/PackedWidth.lean)

The packed loops can keep several table fields in a live register. For example, after a GB01 shift, RCX can equal `0x4830282018100878`. The next shift reads a count of 56. The other bits of RCX can change without changing the selected state. The [EF01 and ER01](register-width.md) invariant that live byte lanes have zero upper bits would fail here.

### What the arithmetic uses

The model carries 64-bit RCX, R8 and RAX. Each input load zero-extends one byte into R8 before scaling the index. `address_fit` proves the selected row lies entirely within the table when the table fits in the address space. `displacement` proves the signed byte offset of each grouped input load agrees with its natural index.

| Form | Operation and next shift count | Event | Final state |
| --- | --- | --- | --- |
| P32 | Shift a dword by CL modulo 32. Copy R8D to ECX and shift left two. | Bit 3 of R8D | Low three bits of R8D |
| P64 | Shift a qword by CL modulo 64. Copy R8D to ECX. | Bit 6 of R8D | Bits 3–5 of ECX |
| GB01 | SHRX shifts a qword by RCX modulo 64 and writes RCX. R8 holds the input. | Bit 6 of ECX | Bits 3–5 of ECX |

The counts follow [AMD64 shift semantics](https://www.amd.com/content/dam/amd/en/documents/processor-tech-docs/programmer-references/24592.pdf#page=89) and [Intel's SHRX specification](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf#page=1331). The grouped proof projects a second copy of ECX into the abstract register pair. That copy has no physical R8 meaning.

### Result and limits

In `Splendida.PackedWidth`, `live` assumes a policy with at most eight states and an immutable table that fits in the address space and matches the policy. The only register premise is that the masked count represents the current state. The theorem proves the next shift count, normalized state and dword addition of the event bit. `walk` threads those register operations through a byte list. `run_result` connects the final shift and OR to the existing [packed step](../proof/lean/Splendida/PackedStep.lean).

`scalar` and `grouped` take the corresponding Lean `ClaimFor`, including either fence setting. For a table that fits and matches memory, a valid seed in the low argument byte and fewer than 2³² supplied bytes, the returned word equals the final policy state times 2³² plus the exact count. Initial R8 and the upper seed bits are unrestricted. Empty scalar runs bypass scaling and masking. GB01 scales and normalizes even then. With empty input and an invalid seed of 8, the state fields are 8 and 0 respectively.

This result concerns arithmetic on a supplied byte sequence. [PackedProof](../proof/lean/Splendida/PackedProof.lean) and [GroupedProof](../proof/lean/Splendida/GroupedProof.lean) supply the existing traversal and schedule results. Instruction interpretation, ABI routing, BMI2 availability for GB01 and readable stable mappings remain premises. No Rust equivalence, linked image identity or speculative execution guarantee follows.

From `proof/lean`, run

```sh
lake build Splendida.PackedWidth
lake env lean -DwarningAsError=true -s 64000 tests/PackedWidth.lean
```
