# Changing the loop without rechecking the table

The additional library entry points `grouped::check_fenced` and `grouped::transfer_fenced` require barriers at both the block and remainder targets. Transfer takes a fenced P64 receipt. Its output is a distinct grouped `Fenced` receipt. Select GB01F with `splendida-grouped --fenced ABI K POLICY CODE` or [replay both fenced images through Lean](fenced-replay.md). See [load ordering](packed.md#load-ordering) for the hardware limits.

[Packed counters](packed.md) · [Independent Rust decoder](../src/grouped.rs) · [Examples](../examples/grouped) · [Kernel theorem](../proof/lean/Splendida/GroupedProof.lean)

GB01 is an optional x86-64 family for a receiver with a P64 byte policy. It processes a fixed number k of transitions together and handles any remaining bytes individually. Permitted k are 2 through 8. There is one spelling per width and ABI. The 14 programs are data to the standalone assistant. The verifier runs without BMI2 or Lean.

A receiver can either check the entire program and its data or transfer an existing P64 claim. Transfer checks the new code and retains the earlier ABI, policy and data by reference. A successful transfer cannot change the seed set. No second pass over the data is needed. A P32 claim is ineligible.

## Standalone use

From the repository root with Rust and Cargo in a shell with binary pipes, run the following. The target directory in this example is Cargo's default.

```sh
cargo build --release --locked --offline
p=examples/states/unicode.ft01
target/release/splendida-packed derive p64 < "$p" > target/rows
target/release/splendida-grouped sysv 4 "$p" examples/grouped/sysv-4.bin < target/rows
python3 -IBSO tests/grouped_replay.py target/release/splendida-grouped
```

The group checker reads exactly 2,048 data bytes, one FT01 file and a regular code file. Exit 0 and empty output mean it accepted that particular snapshot. Exit 2 refuses a claim and exit 3 indicates an invocation or I/O issue. Any failure is terminal for that request. Do not use a file path to identify bytes later. A receiver using the [library](../src/grouped.rs) keeps the borrows.

```rust
let old = splendida::packed::check(layout, abi, policy, scalar_image, data)?;
let grouped = splendida::grouped::transfer(old, 4, new_image)?;
```

The example requires `layout` to be `Layout::P64`. The result has a distinct type. Constructing it does not establish that a particular CPU can execute the program.

## Rule and independent checks

The parser walks exact opcodes, arguments, lane indices and four relative branches. Long branches resolve to the start of the residual test and to the head of the full block. Short branches skip or repeat the single remaining transition. The selected ABI fixes the entry. No alternate registers or suffix bytes are allowed. Each transition loads one unsigned byte, addresses the row at byte index times eight, shifts with SHRX, copies bit 6 to carry and adds carry to the count. Bits 0 to 2 of every field are zero. Consequently the next shift sees just the three state bits multiplied by eight.

The existing P64 obligations cover all 256 rows including absent states. The base address, code and table lifetimes, input length, permitted seed, stable CPU features and calling convention are execution premises. This profile has data-dependent reads. It provides no secret-independent addressing. See [Intel's instruction manuals](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html) and [SHRX](https://www.felixcloutier.com/x86/sarx:shlx:shrx).

The [block proof](../proof/lean/Splendida/Grouped.lean) keeps the pointer and remaining count fixed during a group, visits offsets in order and commits both registers once. It proves that for **every positive block size**, the model has exactly the same final position, count, state and trace as the one-byte countdown. The [instruction theorem](../proof/lean/Splendida/GroupedProof.lean) limits encoding and branch arithmetic to the seven supported widths and relates the masked low register to the existing P64 step. Thus the earlier two-read trace, bounds and return-word proofs apply. The mapping from the ISA to these effects and the correspondence of the independent Rust implementation to Lean remain open assumptions.

## Kernel route

Use Lean 4.19.0. Follow the [packed replay instructions](packed.md) for a literal `SK01` P64 claim. The optional second driver establishes a transfer valid for **every** matching base claim. Run it once per fixed pair.

```sh
(
  cd proof/lean
  lake build Splendida.GroupedProof
  lake env lean -s 64000 --run GroupReplay.lean sysv 4 \
    < ../../examples/grouped/sysv-4.bin > ../../target/transfer.gx01
)
python3 -IBSO tests/grouped_replay.py target/release/splendida-grouped --kernel
```

The second driver accepts the ABI and a single decimal digit 2 through 8. Stdin is the grouped image, maximum 228 bytes for GB01 or 234 for GB01F. It emits `GX01`, one byte each for ABI (1 System V, 2 Windows), k, base length and grouped length, then both code arrays in that order. Require status zero and exact output agreement. No extra bytes. The kernel checks an implication from a specific old image, together with image equality and width facts. A code pair alone gives **no evidence about a particular policy**. Use the same ABI and the exact old image already established in the P64 claim. The accepted table and rows are those of that claim. In Lean use `Splendida.Grouped.apply_transfer` for plain images or `Splendida.Grouped.apply_transferFor` with the selected profile. Both drivers are local replays. A saved transcript can be copied or edited and does not prove a run took place.

The [Rust tests](../tests/grouped.rs) check both routes, all widths, every single-byte replacement in every program (619,395 cases), truncation, extra bytes, mismatched widths and ABIs, incompatible layout and 16,384 single-bit table changes. The [process replay](../tests/grouped_replay.py) includes six optional kernel refusal cases. It compares each positive code pair with the literal files. These are finite acceptance tests. They do not establish a general correspondence theorem between the Rust and Lean parsers.
