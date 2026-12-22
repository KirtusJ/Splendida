# From typed byte lanes to 64-bit registers

[EF01](fold.md) · [ER01](register.md) · [Lean tests](../proof/lean/tests/RegisterWidth.lean)

At every **completed rule** in a decoded EF01 or ER01 body, each live lane in the wider model holds the zero extension of its byte in the original model. The lane names denote the general-purpose registers R8, R10 and R11. The result covers every input byte, every state byte, every prior 32-bit tally and every initial 64-bit value of R11.

The boundary matters. An ER01 bank can hold a full table word in R11 while choosing a nibble. In a window, SETB can leave `0x81044201` in R8 after setting its low byte to one. The following MOVZX makes the register equal to one. A state substitution can place any 32-bit constant in R10D before masking. All three operations restore the invariant at their exit.

### What the proofs connect

All names in the table are relative to `Splendida.RegisterWidth`.

| Module | Result |
| --- | --- |
| [RegisterWidth](../proof/lean/Splendida/RegisterWidth.lean) | `boundary` infers the type after any prefix of a decoded EF01 body and proves zero upper bits for each live lane. `accepted` relates the resulting state and EAX addition to the decoded step. |
| [RegisterWidthOps](../proof/lean/Splendida/RegisterWidthOps.lean) | `ER.bank_eq`, `ER.replace_eq` and `ER.window_eq` derive the byte or bit result from wider operations. The window argument includes wrapping subtraction, the borrow mask, shift masking, register bit selection, either polarity and the final MOVZX. |
| [RegisterWidthER](../proof/lean/Splendida/RegisterWidthER.lean) | `ER.annotates` recovers literals at the existing decoder's rule boundaries. Erasing those annotations gives the original rules. `ER.decode_sound` proves the converse acceptance implication and step agreement. `ER.boundary` covers every prefix of that annotated body. |
| [RegisterWidthLoop](../proof/lean/Splendida/RegisterWidthLoop.lean) | `Loop.indexed` starts from `Representation.check` and `Loop.countdown` from `RegisterProof.check`. Each produces a traversal for the same image, policy, map and ABI, with the corresponding [cursor](../proof/lean/Splendida/Cursor.lean) or [countdown](../proof/lean/Splendida/Countdown.lean) result. |

The ordinary rules distinguish byte and dword operations. The immediate logical and comparison forms use byte operands. Register-register logic and comparison use dwords. NEG and SETcc write a single low byte, preserving the old high 56 bits. A dword write clears the high 32 bits. This explains why writing only R11B cannot establish a fresh live temporary. The operation widths follow [AMD64 Volume 1, §3.4.5](https://www.amd.com/content/dam/amd/en/documents/processor-tech-docs/programmer-references/24592.pdf#page=108). The compound calculations use the [Intel shift-count rules](https://www.intel.com/content/dam/www/public/us/en/documents/manuals/64-ia-32-architectures-software-developer-vol-2b-manual.pdf#page=585) and [AMD register BT semantics](https://www.amd.com/content/dam/amd/en/documents/processor-tech-docs/programmer-references/24594.pdf#page=162).

### Traversal and premises

Let `n` be the low 32 bits of the length. The base is a 64-bit value and the mathematical sum `base + n` must be at most 2⁶⁴. The seed argument's low byte must encode the chosen policy state. The initial values of the remaining argument bits and scratch lanes are unrestricted. Input memory is modeled as a fixed function of the address.

The loop reads exactly the addresses `base + i` in order for `0 ≤ i < n`. It carries the previous R11 into the next iteration. A zero length reads nothing. The indexed loop exits with R9 equal to `n`. The countdown loop exits with EDX zero and R9 equal to `(base + n) mod 2⁶⁴`, so a wrap after the last read is allowed. A shift and OR return the policy count in bits 0–31, the encoded final state in bits 32–39 and zeros above them.

This is a refinement of the decoded register and loop operations. The interpretation of opcodes and fixed fragments, ABI argument routing, instruction fetch, branch targets, stack and return behavior, actual memory access rights and interference-free execution remain premises. There is no Rust-to-Lean equivalence result, linked-code identity check or claim about speculation. The original replay driver and its receipt format are unchanged. Other profiles need their own arguments.

### Check locally

From `proof/lean`, use the pinned Lean toolchain.

```sh
lake build Splendida.RegisterWidthLoop
lake env lean -DwarningAsError=true -s 64000 tests/RegisterWidth.lean
```

The tests distinguish byte and dword behavior using deliberately dirty registers. They check a rejected first SETcc on R11B, an accepted EF01 policy, a Windows ER01 example matching the rotating body in [tests/register.rs](../tests/register.rs), a separate accepted ER01 policy and edits to the width, shift, MOVZX and ABI. Two-byte traversals end exactly at 2⁶⁴. The zero-length cases set nonzero high length bits. The test inputs are inert data.
