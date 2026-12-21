# Literal replay of threshold judgments

[Instruction model](Splendida/ThresholdStep.lean) · [Claims](Splendida/ThresholdRecord.lean) · [Kernel replay](ThresholdReplay.lean) · [Examples](tests/Threshold.lean) · [Consumer controls](../../tests/threshold_replay.py)

A receiver can check a claim about **why** a predicate was refused, as well as a claim of success. A correct report of a wrong register is useful in a build system. A confirmed mismatch can supply an input for a regression test. In neither case should a successful proof be interpreted as permission to call the function.

## Meaning of a claim

The receiver chooses the low word of RDI or RCX and a 32-bit unsigned inclusive bound. For every input, the desired full RAX is 1 at or below that bound and 0 above it. The remaining fourteen non-stack GPRs and ordinary data must retain their entry values. A normal near return loads the preexisting address at the stack top and adds eight to RSP. The model discards the final two arithmetic flags that it tracks.

The optional Lean route decodes one instruction at a time from a remaining byte list. The non-return steps advance the program counter by the length of the consumed prefix. The last instruction must be an ordinary return at the exact end. The grammar accepts only four-instruction sequences. A candidate has to match its full re-encoding. The control operations clearing EDX and writing EDI to itself have step meanings but cannot occur in an accepted program.

| Result | Consequence for these bytes | Theorem |
|---|---|---|
| Outside | Neither register has a matching source in this grammar | `unsupported_iff` |
| Other register | The named register occurs in an exact encoding and differs from the requested one | `port_iff` |
| Accept | Exact requested encoding, the specified four instruction addresses and the complete normal postcondition for every entry state | `accepts_iff`, `schedule` |
| Mismatch | Distinct observed and expected Boolean values at the claimed word, with correctness at **all** smaller words | `least` |

`original` identifies System V emission with [the SP01 encoding](Splendida/Bytes.lean). `instruction_refinement` relates the four steps for **either** register to the [word-level calculation](Splendida/Machine.lean). The input may have arbitrary upper bits, accumulator and modeled entry flags. The SBB control checks an independent natural-number formula with the modulus added before subtraction. Omitting it would make a natural subtraction saturate instead of wrapping. The adverse examples also cover a missing accumulator clear, condition changes at equality, a sign-extended short operand, an omitted negation, an extra register effect and the wrong argument.

The step evaluator uses the incoming code list for instruction selection. It records virtual addresses and does not fetch instructions from a paged memory image. Only the modeled stack read occurs on return. No store exists in these rules. No conclusion follows for a different instruction set, executable permissions, a loader, imperfect callers, interrupts, faults or the absence of transient effects. Addresses wrap as words in the evaluator. Applying it to a real call presumes valid uninterrupted execution, a valid non-wrapping instruction and stack range, immutable code and ordinary memory. See [the two-register contract](https://github.com/KirtusJ/Emperor/blob/0f981af9139438f099a813f9743f64869af94ea5/languages/x86-64/two-abi/SPEC.md) and [processor observations](https://github.com/KirtusJ/Emperor/tree/0f981af9139438f099a813f9743f64869af94ea5/languages/x86-64/two-abi/processor).

The [ACL2 x86 work of Goel et al.](https://www.cs.utexas.edu/~hunt/fmcad/fmcad14/proceedings/18_goel.pdf) uses an executable user-level ISA model for machine-code verification, including system calls. [Rattle's processor model](https://github.com/anthropics/rattle/tree/main/x86-model) covers a far larger machine, including memory order and paging. The deliberately small projection here allows a reader to inspect every operation needed for the one predicate family. It has no proved correspondence with either of those models or with a physical processor.

## Local proof input

Use this format only as a replay fixture. There is no change to SP01, to the native function or to the independent [Rust API](../../src/threshold.rs).

A batch has 1 through 512 records in order. Each has one unsigned length byte followed by exactly that many bytes. Count the 12-byte field block and the 0 through 32 source bytes, excluding the length byte itself. An empty function can only receive an outside judgment. All words are unsigned little endian.

| Payload bytes, zero based | Field |
|---|---|
| 0 | Requested register, 00 for EDI or 01 for ECX |
| 1–4 | Requested inclusive limit |
| 5–11 | Answer below, including all reserved bytes |
| 12–end | Exact source, with no padding |

| Tag at 5 | Bytes 6–11 |
|---|---|
| 00 outside | Six zeros |
| 01 other register | Register found, then five zeros |
| 02 accept | Six zeros |
| 03 mismatch | First input as a word, actual bit, expected bit |

A bit is exactly 00 or 01. For instance, the following 21 bytes describe a body testing EDI strictly below 11 against a receiver asking for an inclusive limit of 11. The first disagreement is 11, with actual 0 and expected 1.

```text
14  00  0b 00 00 00  03 0b 00 00 00 00 01  83 ff 0b 19 c0 f7 d8 c3
```

## Run and interpret

Use Lean 4.19.0 from a trusted, freshly built checkout in this directory. Python is only used by the optional process tests.

```sh
lake build Splendida.ThresholdRecord
lake env lean tests/Threshold.lean
python3 -IBSO ../../tests/threshold_replay.py
```

For a local fixture, run `lake env lean --run ThresholdReplay.lean < batch.bin > answer.bin` using binary-safe pipes and an unused output path. Require status zero **and** equality of the entire ordered echo with the retained batch. Status 1 indicates a disagreed judgment, 2 malformed framing or fields, 3 usage or caught I/O failure and 4 a failed kernel check or control. Discard output on any failure or timeout. A producer must supply EOF. The reader checks the 23,040-byte maximum with one extra byte. A host should independently bound time and memory.

Before accepting anything, the driver checks valid examples and asks the kernel to reject a false premise, an incorrect approval and an altered source. It then constructs a closed application of `checked` for each literal payload. The premise is supplied by reflexivity at true. The kernel has to reduce the check on those exact literals for it to type-check. No submitted Lean source, tactics or declarations are accepted. The process discards each temporary environment. Preliminary evaluation may cause refusal, but cannot by itself produce a successful response.

The tests cover mixed verdicts, reordered and repeated records, a stricter caller asking for 10 receiving a valid approval for 11, an incorrect witness, malformed fields, last-record failures and both size limits. All records in a swapped pair can be true. Comparing an unordered set or accepting a greater bound can still authorize the wrong claim. An application wanting only approvals must construct **all** expected records with tag 02, exact policies and exact code before comparison. A correct echo containing any other tag is insufficient.

These controls check binding, not authenticity. An untrusted echo service can simply copy a request. Trust in the local driver, framing, imported modules, kernel, process and consumer remains necessary. Literal replay discharges individual claims without trusting a Rust verdict. It does not establish a refinement theorem for the Rust checker or a general proof of its compilation. The standalone assistant has no dependency on this optional route.
