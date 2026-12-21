# Preserving state across native implementations

For repeated calls, [indexed replay](indexed.md) can check the same contract with two byte lookups per input on supported tables.

For a stream processed in chunks, two known functions may agree on every observation yet use different bytes for the same pending state. Raw bytes are local to a particular implementation. Splendida keeps the state in **the receiver's coordinates**. At each boundary it asks the next checked image for that state's representation.

## A split that changes the answer

Take a scanner that counts completed, disjoint `/* ... */` spans. Give the first function a single slash and the next function a star followed by a slash. In the first image, state 1 (pending slash) has representation 2. The next image uses 2 for state 2 (already inside a span). The byte 2 is legal in both.

| Handoff | Next logical state | Completed after the suffix | Final state |
|---|---|---:|---|
| Decode and re-encode | Pending slash | 0 | Inside |
| Copy byte 2 | Inside | 1 | Outside |

The pending slash consumes the first star to open a new span. That star cannot also close it. The [formal example](../proof/lean/tests/Switch.lean) checks both suffixes.

## Choosing the boundary

Use [fold::stream](../src/fold/stream.rs) after the caller selects a [canonical table and checks its images](fold.md). No native execution takes place inside the library. The host supplies a synchronous callback that accepts a borrowed request or returns `None`.

| Type | Meaning after a successful call |
|---|---|
| `Stream` | The returned count and state agree with replay on exactly the supplied slice. |
| `Reports` | The word is well formed. The caller trusts the computation and binding. |

The two types have no conversion. A false in-range answer can enter a log. Presenting the log as a replayed stream is a compile error. Both borrow the policy. Each operation requires exclusive mutable access. Neither exposes a constructor from a total, a raw seed or a count-equivalence witness.

```rust
use splendida::fold::{Checked, stream::{Failure, Request, Stream}};

pub fn receive(
    stream: &mut Stream<'_>,
    implementation: &Checked<'_>,
    position: u64,
    input: &[u8],
    local: impl FnOnce(Request<'_>) -> Option<u64>,
) -> Result<u64, Failure> {
    stream.check(implementation, position, input, local)?;
    Ok(stream.events())
}
```

A host can compare the exact ABI and image against a short list of fixed builds it owns, then invoke the corresponding reviewed symbol. Never use the image bytes as a callable address. The packed result has a u32 event count in bits 0–31 and the *current* implementation's state byte in bits 32–39. Bits 40–63 must be zero. The API checks the following conditions.

1. Require the exact same table bytes and the expected starting offset. Check the u32 chunk length and u64 end before the callback.
2. Encode the pending abstract state with the supplied checked map. On return, use the same map for inverse lookup. A refusal, unknown state, impossible count or changed state on empty input stops the operation.
3. For `Stream`, independently walk the receiver's runs. Require both the new count and state. Commit offset, total and state together only after success.

Dropping, failing or unwinding the callback cannot roll back its own file or UI side effects. The host owns those. Offset checks catch an explicitly reported gap or overlap. Refeeding a prior slice with the expected next offset can still pass. An application must bind its source and manage cancellation. There is no persistent checkpoint, imported state, file identity or authorization for the callback. Neither type attests which processor instructions ran.

## Static and dynamic checks

A byte that represents one state in both automata can still mean different things. The [regex-automata API](https://docs.rs/regex-automata/latest/regex_automata/dfa/trait.Automaton.html) also scopes a valid state ID to its automaton. [zlib](https://zlib.net/manual.html) illustrates the separate responsibility of tracking consumed input. [TypeScript narrowing](https://www.typescriptlang.org/docs/handbook/2/narrowing.html#discriminated-unions) motivates distinguishing outcomes at the point of use. These Rust types use private fields, separate nominal types and [borrowing](https://doc.rust-lang.org/book/ch04-02-references-and-borrowing.html). Matching lifetimes do not imply byte equality. Policy equality and return words remain runtime decisions.

Replaying costs a pass over the supplied bytes. Each step searches a row of at most 256 runs. Comparing policies can also cost a scan of the table, and decoding the seed examines at most 256 representatives. There is no heap allocation in this library path. The formal theorem is about [the modeled instructions and lookup](../proof/lean/Splendida/Switch.lean), with one table and an arbitrary sequence of segments. It does not prove this Rust implementation refines Lean. See the [kernel instructions](../proof/lean/Streaming.md).

```sh
cargo test --offline --locked --lib --test stream
cargo test --offline --locked --doc
```

[Directed cases](../tests/stream.rs) include equal counts with different hidden states, an incorrect in-range result, mixed register conventions, exact table identity across distinct buffers, failed calls followed by a retry, and the largest table. The internal boundary test places the offset at 2⁶⁴ − 2 without allocating a file of that size.
