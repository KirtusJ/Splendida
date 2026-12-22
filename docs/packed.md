# Checking a read-only transition table

### Load ordering

Applications that require a fence call `packed::check_fenced`. Its receipt type `Fenced` is distinct from the ordinary `Checked` result. P32F and P64F must branch to an LFENCE immediately before the next guarded input load, including loop continuation. Select `p32f` or `p64f` in the Rust `check` command or Lean driver. Table derivation still takes `p32` or `p64`. [Fenced replay](fenced-replay.md) checks the literal images, branch targets and architectural read schedules.

[Intel's guidance](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/advisory-guidance/bounds-check-bypass.html) and [AMD's recommendations](https://www.amd.com/content/dam/amd/en/documents/resources/software-techniques-for-managing-speculation.pdf) motivate checking placement and the deployment's serialization conditions separately. Neither the presence of these bytes nor architectural address bounds establish cache isolation or constant-time execution.

### Original table interface

P32 and P64 are optional four-argument byte counters. They move policy-specific work out of a loop's instruction stream. The original vocabulary is four literal leaves. The Rust library also checks four independently selected fenced forms. An application chooses a [transition policy](fold.md) in FT01 and supplies the lookup bytes. Splendida checks which policy the **combination** implements. The same code can implement very different policies.

## Standalone use

The [fixtures](../examples/packed/) and three corresponding [policies](../examples/states/) are local. In a POSIX shell from the root, write the untrusted proposal to a new directory. The second command demands a policy independently of the proposal.

```sh
cargo build --offline --locked --release
s=target/release/splendida-packed
t=examples/states/unicode.ft01
c=examples/packed/p32-sysv.bin
dir=$(mktemp -d) || exit 2
"$s" derive p32 < "$t" > "$dir/rows" &&
  "$s" check p32 sysv "$t" "$c" < "$dir/rows"
```

Choose the profile and ABI at the receiver. Use `p64` for the wider rows and `windows` for Windows x64, selecting the corresponding file. `derive` reads one binary FT01 snapshot from stdin and emits raw data. `check` reads the data from stdin and is silent on success. Status 0 means success, 1 means a transition differs, 2 covers format and scope errors including nonzero padding and 3 covers usage or I/O failure. Discard all output on a nonzero status. Never use a prior success to authorize a file reopened by name.

The [library](../src/packed.rs) separates `Proposal` from `Checked`. The checked value borrows the exact code, data and policy and records the layout and ABI. It has no call method. The [count-only observer](observation.md) and [state-encoding checker](fold.md) retain their existing interfaces.

## Contract

The leaf arguments are an input pointer, a 32-bit byte length, a seed byte and a pointer to an immutable table. The result has a 32-bit count and the successor state in bits 32 to 34. All higher bits are zero. Use a valid policy state, generally zero at the start. An empty input preserves the seed. Each transition produces a single event bit. The input, lookup table, program, ABI and return path must remain valid through the call. In particular, indexing the table by the input reveals address information. Use only when this is acceptable.

The FT01 state count must be 1 through 8. The largest possible table is 6,149 policy bytes. For every byte b, row b has eight fields in increasing state order, including all entries that are impossible to reach. An absent state has a zero field. Each live value is `successor + 8 × event`.

| Layout | Row size | Serialized field for state s | Data size |
|---|---:|---|---:|
| P32 | 4 bytes | Value in bits 4s through 4s + 3 of the little-endian word | 1,024 bytes |
| P64 | 8 bytes | Value times eight in byte s. Bits 0, 1, 2 and 7 must be clear | 2,048 bytes |

Both use the policy state's **literal index** across calls. No representation search or SF01 input is involved. The fourth argument is a new read authority. Never retry a different profile automatically. A changed policy can have the same data when zero rows are added. Preserve policy identity separately when transferring active state.

## Independent proof route

[Packed.lean](../proof/lean/Splendida/Packed.lean) builds the canonical serialization and proves that one complete little-endian row load selects the specified field. [PackedStep.lean](../proof/lean/Splendida/PackedStep.lean) proves the table address bound, the slice correspondence and a register invariant. After shifting a row, other fields can remain in the register. Only the masked shift count and the final low three state bits are relevant. The two layouts have distinct invariants.

[PackedProof.lean](../proof/lean/Splendida/PackedProof.lean) uses the [countdown theorem](../proof/lean/Splendida/Countdown.lean) to cover all lengths in the input domain. It relates the final register, count, packed answer, input pointer and read addresses to every prefix of the parsed FT01 policy. The trace describes one input byte followed by a table word, and excludes instruction fetch, speculation and the return mechanism. Memory is immutable. The data and input regions may overlap if both content requirements hold. The address bounds require both regions to fit. An empty run uses a logically normalized entry state whose exit is the original seed.

With the [optional Lean toolchain](../proof/lean/README.md), replay the fixtures from the repository root.

```sh
python3 -IBSO tests/packed_replay.py target/release/splendida-packed --kernel
```

The [literal driver](../proof/lean/PackedReplay.lean) accepts `LAYOUT ABI POLICY CODE` and reads the data on stdin. It limits the policy to 1,024 bytes and the code to 66 bytes for plain images or 69 for fenced images. A positive result requires a closed theorem under the selected mode and ABI with the **actual three byte lists** as arguments. The response is `SK01` followed by four fields, then the raw code, policy and data in order.

| Field | Encoding |
|---|---|
| Row width | 4 or 8 as one byte |
| Convention | System V 1 or Windows 2 as one byte |
| Code length | One byte |
| Policy length | Two bytes, little endian |

Require status zero and compare the whole receipt in the same interaction. Replaying a saved receipt by itself proves nothing. The proof assumes the documented instruction effects, mapping of literal code to those effects, calling convention and readable memory. No theorem equates the Rust receiver to the Lean definitions or a linked symbol to a running processor.

## Evidence

The [standalone process suite](../tests/packed_replay.py) checks both conventions and both widths on each policy. Its optional kernel route includes changed data and changed code. The [Rust tests](../tests/packed.rs) include the largest legal FT01 policy, wrong receiver cases, reserved bits and exact boundary errors. In release mode they change each individual bit of both mail tables, 24,576 changes in total. The model intentionally makes no claim about statistical independence of those edits, general parser safety or speed. To check a minimum number of distinct states separately use the [control bound](states.md).
