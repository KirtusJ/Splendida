# Indexed replay of small stream policies

[Stream](stream.md) · [Scoped receiver](../src/fold/stream/indexed.rs) · [Tests](../src/fold/stream/index_tests.rs) · [Lean specification](../proof/lean/Splendida/ReplayIndex.lean)

Ordinary replay searches the runs in a [transition table](fold.md) for each byte. A receiver which expects to read many chunks can trade a one-time setup cost and **512 bytes of table storage** for two indexed reads per byte. The original policy, stream metadata and the borrow are additional storage. Neither path allocates a heap, installs a program or authorizes a callback to load code.

## Using a scoped view

```rust
use splendida::fold::{Checked, stream::{Failure, IndexError, Request, Stream}};

fn check_batch(
    s: &mut Stream<'_>, code: &Checked<'_>, chunks: &[&[u8]],
    mut report: impl FnMut(Request<'_>) -> Option<u64>,
) -> Result<(), Failure> {
    match s.indexed() {
        Ok(mut fast) => {
            for &chunk in chunks {
                fast.check(code, fast.offset(), chunk, &mut report)?;
            }
        }
        Err(IndexError::TooManyStates | IndexError::TooManyClasses) => {
            for &chunk in chunks {
                s.check(code, s.offset(), chunk, &mut report)?;
            }
        }
        Err(IndexError::Inconsistent) => return Err(Failure::InvalidModel),
    }
    Ok(())
}
```

The example chooses ordinary replay if the optimization cannot represent the policy. An inconsistency is an error. Each call commits one chunk. A later failure leaves earlier accepted chunks intact. Reading a file, consuming an external message and other effects of the callback remain the application's responsibility.

An `Indexed` value borrows one stream exclusively. The application cannot install another table, pass in an index of its own, replace the borrowed stream, or promote unverified reports to a replayed stream. Dropping the view returns use of the original stream with its current progress. Prepare another view after [changing the policy](handoff.md).

## Construction

* Use at most 16 states and at most 16 classes of bytes. Two bytes can share a class exactly when they produce the same successor **and event** in every row, including rows never visited by the current stream. This is the same grouping principle used for [byte classes in regex-automata](https://docs.rs/regex-automata/latest/regex_automata/dfa/dense/struct.Config.html#method.byte_classes).
* Start with all bytes together. For each row distinguish the pair consisting of the previous class and that row's output. After processing k rows, equal classes mean equal columns on those k rows. An extra row can only split classes. More than sixteen at any stage suffices to decline the optimization.
* Store one class per byte. In the second array, row `q` and class `c` have index `16*q+c`. The cell stores `16*next+event`. Use only the high nibble of the previous cell in forming the next address.
* Recheck the generated arrays against all state/byte pairs by the ordinary table lookup, including the full low nibble. The construction expands runs while the recheck searches endpoints. This is a consistency check on a shared parser. Both implementations could agree on a parsing mistake.

Only a validated map can reach the loop. A nonempty successful step yields a represented state and one bit. The empty call preserves its input state. At each byte the number of events is at most the number of bytes processed. The existing staging step checks the ending offset and reported count before the replay comparison. A wrong result, even a well-shaped word with a single event difference, cannot advance the checked cursor.

## Verification boundary

[ReplayIndex.sound](../proof/lean/Splendida/ReplayIndex.lean) proves equality of the decoded final state and count for any input list and any starting state, conditional on acceptance of the candidate layout by the Lean model. It models the packed state and both byte lookups. The proof does not assume the constructor picked a particular partition. The [member-count fixture](../proof/lean/tests/Index.lean) also rejects a missing colon event and a lost escape distinction.

Rust constructs the arrays separately. Its test compares both arrays and the 38-byte policy against [the common fixture](../tests/data/members.reference). The optional Lean test emits the 550 bytes for comparison. These are test data only. No production API imports them. This gives one concrete correspondence in addition to the general theorem. A proof of the Rust source or compiler remains open. The test suite also tries every single-bit change to a fully populated example, rejects a seventeenth class emerging on the last row and exercises rollback at the last representable stream position.

From the Splendida root use a trusted checkout and the pinned toolchain.

```sh
cargo test --offline --locked --lib indexed
cargo test --offline --locked --doc
(cd proof/lean && lake build Splendida.ReplayIndex)
python3 -IBSO tests/index_replay.py
```

Benchmark setup and hot traversal together on the intended workload. A short stream can end before the extra work pays for itself. The ordinary path remains available for all supported policies.
