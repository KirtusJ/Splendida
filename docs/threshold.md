# Unsigned predicates under two calling conventions

The experimental [library rule](../src/threshold.rs) checks whether a complete function implements an unsigned 32-bit predicate `x ≤ k`. The caller supplies the calling convention, the limit and the original bytes. The library borrows the input. It has no loader and never invokes the program.

[SP01](interface.md) still uses System V alone. A packet containing a Windows body is outside SP01. The new rule has a separate proof type and no packet format.

## Example

The two bodies differ only in the argument register. The comparison is strict, so the operand 11 implements the inclusive limit 10.

```rust
use splendida::threshold::{prove, Abi::{SystemV, Win64}, Failure};

let win = [0x83, 0xf9, 0x0b, 0x19, 0xc0, 0xf7, 0xd8, 0xc3];
let sys = [0x83, 0xff, 0x0b, 0x19, 0xc0, 0xf7, 0xd8, 0xc3];
assert_eq!(prove(Win64, 10, &win).unwrap().source(), &win);
assert_eq!(prove(SystemV, 10, &sys).unwrap().source(), &sys);
assert_eq!(prove(SystemV, 10, &win).unwrap_err(),
           Failure::WrongConvention { found: Win64 });
assert_eq!(prove(Win64, 11, &win).unwrap_err(),
           Failure::Mismatch { x: 11, actual: false, expected: true });
```

## Contract and decisions

System V uses the low 32 bits of RDI. Windows x64 uses the low 32 bits of RCX. Assume immutable instruction bytes, ordinary 64-bit execution, valid caller setup including Windows home space where required, and a readable stack with a valid return address. The normal result occupies **all of RAX** and is either zero or one. The other general registers retain their entry values except that RSP advances by eight. Ordinary data memory is unchanged. No guarantee is made about arithmetic flags.

1. The parser must account for the complete instruction sequence, including the return. An unsupported spelling gives `Outside`, even when its behavior is correct.
2. A complete spelling with the other argument register gives `WrongConvention`. Even an always-true function has a structural convention. An input distinguishing the two registers need not exist.
3. Let `c` be the little-endian operand, sign-extended to 32 bits for the short encoding. The exclusive cutoff `t` is `c` for below and borrow-negate or `c + 1` for inclusive. Compare it in 64 bits with `k + 1`. If unequal, the smaller cutoff is the first failing input. At every earlier input both predicates are true.
4. For equal cutoffs, reconstruct the permitted spellings from the request and require the same bytes and rule exactly once. The resulting value records the selected convention, limit, rule and original slice.

## How many matching functions?

For each limit there is a wide inclusive encoding. The two strict rules each require a representable successor. A second, short spelling is possible for an operand in [0, 127] or [2³² − 128, 2³² − 1]. These facts give the following counts per convention.

| Inclusive limit | Matching strings per limit | Number of limits |
|---|---:|---:|
| 0 through 126 or 2³² − 128 through 2³² − 2 | 6 | 254 |
| 2³² − 129 | 5 | 1 |
| 127 | 4 | 1 |
| 128 through 2³² − 130 | 3 | 4,294,967,039 |
| 2³² − 1 | 2 | 1 |

The weighted sum is 12,884,902,652. As a second count, each of the three rules has 2³² + 256 possible operands with width counted. Each strict rule loses both spellings of zero because no inclusive limit admits the empty set. This gives the same total. Neither calculation involves enumeration of the whole input space.

## Replay and limits

Run `cargo test --offline --locked --test threshold` from the repository root. The [checks](../tests/threshold.rs) cover the short fields, their wide equivalents, additional wide boundaries, all ModR/M bytes at one operand, and rejection of Windows bodies by SP01. The [Emperor contract](https://github.com/KirtusJ/Emperor/blob/49e568c61d389a31bf106d8a31d35862c987a73f/languages/x86-64/two-abi/SPEC.md) gives exact encodings and links to architecture manuals.

Agreement between the forward and reverse routines is an implementation check. The two share assumptions. The optional [literal replay](../proof/lean/Threshold.md) derives both register conventions from four instruction steps. It checks concrete approvals, register refusals, grammar exclusions and least witnesses. No refinement from this Rust implementation to Lean, hardware, a loader or a caller is claimed.
