# Bounded writes and independent slices

[Counting rule](fold.md) · [Scatter receiver](../src/fold/scatter.rs) · [Cut-state derivation](../src/fold/seams.rs) · [Test data](../examples/scatter/)

EW01 turns an admitted EF01 count into an ordered list of zero-based input positions. The caller has to supply a policy, ABI, counting function, and its checked state encoding. An accepted counting function alone cannot justify writes. The rule also checks the complete proposed EW01 image. The standalone receiver never maps or calls the image.

### Replaying an image

The example emits the position of the second byte of each `1f 8b` pair. It identifies candidate markers. Determining whether a complete gzip member starts there requires separate validation.

```sh
cargo build --release --offline --locked --bin splendida-scatter
dir=examples/scatter
target/release/splendida-scatter check sysv "$dir/gzip.ft01" \
    "$dir/gzip-sysv.ef01" "$dir/gzip-sysv.sf01" < "$dir/gzip-sysv.ew01"
```

Exit 0 means the transfer is admitted. Code 1 rejects the proposed write image, 2 rejects the counting antecedent, and 3 reports invocation or I/O failure. The caller must still enforce immutable storage and the execution contract. Sample input bytes are not code.

### What is checked

The first check is an ordinary EF01/SF01 judgment at the chosen ABI and table. EF01 emits a Boolean event for each input byte. At most one output position per byte is possible. Splendida identifies the event register in that admitted body, recovers both halves of the body around the insertion, and independently checks the write template and every control destination. The emitted index counts consumed input bytes. The slot cursor counts previous events.

| Frame offset | Required value |
| ---: | --- |
| 0 | Readable immutable input pointer |
| 8 | Non-null, aligned, exclusive u32 output pointer |
| 16 | Capacity in u32 entries |
| 20 | Number of input bytes |
| 24 | Encoded starting state byte |

The caller supplies the 32-byte frame and the target ABI. Input length and capacity are unsigned 32-bit values. All referenced regions must remain valid, with nonwrapping address arithmetic and disjoint mutable storage. Empty slices are never dereferenced. Execution assumes the checked bytes, intended calling convention and a valid host return.

When capacity is at least the number of input bytes, the bound permits immediate emission. Otherwise a count-only pass computes the exact need. A shortage leaves the buffer unchanged and returns bit 63 plus the required count. If the count fits and is positive, the loop restarts at the initial state. A successful word contains the event count in bits 0–31 and the final machine state in bits 32–39, with no other bits set. Unused slots are preserved. There is no promise of rollback on machine faults or abnormal termination.

`Checked::observe` independently replays the receiver's table, compares the full returned word and checks the entire initialized before/after slot arrays. Its API uses logical states. It checks final values. A write that subsequently restores its old value is invisible to this interface.

### Computing a worker's initial state

Let T(s,b) be the policy's next state, starting from s₀. Derive D(b) = T(s₀,b). Check T(D(a),b) = D(b) for every pair of bytes a,b. The implementation compares each distinct successor row only once. The event bits are allowed to vary with state.

This test is necessary for every nonempty prefix to have a final state determined by its last byte. Compare prefixes [b] and [a,b]. It is sufficient by induction on the prefix. An unreachable row can disagree without affecting a start-specific certificate. On failure `Error::Conflict` supplies both prefixes and final states. Rejecting this rule says nothing about longer lookbacks.

```rust
use splendida::fold::seams::Cuts;
// State 1 remembers a preceding 0x1f. Only its 0x8b transition emits.
let policy = b"FT01\x01\x1e\0\0\x1f\x01\0\xff\0\0\x1e\0\0\x1f\x01\0\x8a\0\0\x8b\0\x01\xff\0\0";
let cuts = Cuts::derive(policy, 0).unwrap();
assert_eq!(cuts.after(&[]), 0);
assert_eq!(cuts.after(&[0x00, 0x1f]), 1);
```

Every worker uses the same admitted policy. For a cut at input offset i it starts at `cuts.after(&input[..i])`. Translate each local index by i and concatenate in input order. The [optional Lean proof](../proof/lean/Splendida/Seams.lean) treats arbitrary lists of chunks, including empty ones. A [numerical reservation proof](../examples/order/reservation.spo1) covers disjoint slot intervals across a quotient/remainder boundary. These facts concern the mathematical layout. Scheduling, alias exclusion, data lifetime and publication require independent enforcement.

The [state tests](../tests/seams.rs) cover every one of the 729 transition graphs on three states and two byte classes at every start. Of the 2,187 claims, 411 pass. The other 1,776 give concrete distinguishing prefixes. Separate controls exercise all 256 states and the last byte. The [image tests](../tests/scatter.rs) cover prefixes, every single-bit edit of the sample image, every result bit, the output suffix, shortage and a stateful cut.

### Proof boundary

The [trace](../proof/lean/Splendida/Scatter.lean), [write pass](../proof/lean/Splendida/Write.lean), [slot bounds](../proof/lean/Splendida/Slots.lean) and [merge laws](../proof/lean/Splendida/Seams.lean) are checked over functional models. The standalone Rust receiver requires no Lean runtime. Theorems do not derive the semantics of arbitrary x86 bytes, the Rust recognizer, the host process or speculative execution. EW01 permits a specific write pattern. It grants no authority to execute arbitrary stores, nested calls or stack manipulation.
