# Stopping at the first fault

A byte counter can return the right count on every input yet finish in a state that permits more events. An early return needs a stronger contract. The caller names a fault state `z` in a canonical FT01 table. The [checker](../src/fold/first_fault.rs) tests one equality on every state and byte, including seeds unreachable from the default start.

```text
mark(q) + event(q, b) = mark(next(q, b))
mark(q) = 1 if q = z, otherwise 0
```

The sum is ordinary integer addition. Starting in `z` forces silence and absorption. A transition from outside `z` emits exactly on entry. Adding the equalities along a run leaves its event total equal to the difference between the two endpoint marks. Conversely a whole-run guarantee for all seeds includes the one-byte case. The [Lean proof](../proof/lean/Splendida/FirstFault.lean) gives both directions, the full-state stopping rule, and preservation under an agreeing state encoding. It also checks the five-state interlock from its literal FT01 bytes.

## Standalone use

Supply an inclusive representation of every state in the SF01 certificate. The state argument is a canonical decimal label in the table. A command for an ER01 image on the System V convention takes this form.

```sh
splendida-fold check-fault 4 er01 sysv policy.ft01 sysv.bin < sysv.sf01
```

The command checks the image, policy, representation and additional law in that order of obligations. It never calls the submitted code. Omit `er01` to select EF01. Success returns zero with no output. Exit 1 reports a semantic disagreement, 2 a malformed operand or a missing state, 3 an invocation or I/O error. For example, `pair-windows.bin` in [the CRLF example](../examples/fold) correctly counts pairs and fails the extra property for either state. See the [command tests](../tests/first_fault_cli.py).

```rust
use splendida::fold::first_fault::{FirstFault, Outcome};
// Any nonzero byte enters state 1. Once there, every input is silent.
let table = b"FT01\x01\x00\x00\x00\xff\x01\x01\xff\x01\x00";
let law = FirstFault::check(table, 1).unwrap();
assert_eq!(law.scan(0, &[0, 0, 9, 9]), Ok(Outcome::Entered(2)));
assert_eq!(law.scan(1, &[9]), Ok(Outcome::Already));
assert_eq!(law.scan(0, &[0]), Ok(Outcome::Clear(0)));
```

`representative` requires a checked program for the same policy bytes. A caller using a separately authorized native implementation can stop once a block returns this representative. A clean starting state gives count one on first entry. Starting in the fault state gives zero. The Rust scan can also report the exact byte offset. The block endpoint theorem alone establishes the count and final state.

## What can still go wrong

The rule applies to one uninterrupted record and this particular result. A caller still owns cursor advancement, any checksum, other observers, framing and reset logic. Early return reveals information through timing. Use full processing when the suffix must be observed or when skipping it is unacceptable. The Lean development does not verify Rust, instruction fetch, native execution authority or the meaning assigned to input bytes.
