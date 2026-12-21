<picture>
  <source media="(prefers-color-scheme: dark)" srcset="design/dark.png">
  <source media="(prefers-color-scheme: light)" srcset="design/light.png">
  <img alt="Splendida" src="design/light.png" width="720">
</picture>

# Proof assistance for binary programs

[Unsigned predicates](docs/threshold.md) · [Stateful byte streams](docs/fold.md) · [Finite invariants](docs/invariant.md)

Splendida is a standalone proof assistant for bounded binary program claims. The first profile checks [Emperor x86-64](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64) unsigned predicates. It either constructs a proof under the profile's rules, finds the smallest input that contradicts the requirement, or reports that the source is outside the supported language.

[Binary interface](docs/interface.md) · [Proof method](docs/method.md) · [Optional Lean replay](proof/lean/README.md) · [Evidence and limits](review/results.md)

The [stream receiver](docs/fold.md) can find and verify a one-byte representation per state for a bounded native traversal. Its CRLF examples include two working implementations and a well-typed program that loses a pair across a boundary.

A separate [experimental library rule](docs/invariant.md) checks finite inductive invariants. An application supplies the state type and the possible steps. The [finite comparison](review/closure-results.md) covers all four-state systems with up to two successors per state. The rule is independent of the SP01 file format.

The experimental [two-convention rule](docs/threshold.md) compares complete Windows x64 and System V functions with a caller-selected predicate. It is a library interface. SP01 files retain their original System V interpretation.

## Build once

The Rust library uses `no_std`, has no external dependencies and allocates no heap for proof search. The command-line interface uses the Rust standard library for binary I/O. Both build without Lean, Python, a network connection or a package download on a system with Rust and its linker installed.

```sh
cargo build --offline --locked --release
cargo test --offline --locked
```

## Check a program

The example request contains the limit 10 and eight bytes of native source. This shell example requires binary redirection. The output must match the complete input, and the checker must exit successfully.

```sh
work=$(mktemp -d) || exit 2
./target/release/splendida < examples/ten.sp01 > "$work/answer" &&
cmp -- examples/ten.sp01 "$work/answer"
```

The operating application chooses the requirement independently. On Windows or in an editor, use [the desktop binding](https://github.com/KirtusJ/Emperor/tree/main/bindings/rust) or call the library directly. Checking does not assemble, load or execute the submitted program.

```rust
use splendida::sp01::{prove, Failure};

let bytes = [0x83,0xff,0x0b,0x19,0xc0,0xf7,0xd8,0xc3];
let proof = prove(10, &bytes).unwrap();
assert_eq!(proof.source(), &bytes);
assert_eq!(prove(11, &bytes).unwrap_err(),
           Failure::Mismatch { x: 11, actual: false, expected: true });
```

## What the result means

SP01 assumes the System V AMD64 register convention and a normal return. It covers six literal instruction shapes for one family of functions. The proof value borrows a particular immutable buffer and records the rule and bound. The requesting application decides what, if anything, to do next. A success response alone carries no authority outside that interaction.

The [optional Lean project](proof/lean/README.md) has its own implementation, a proof about that model and a separate path for kernel checking a concrete request. The standalone executable has no formal refinement proof to Lean. No general x86 verifier, hardware certification, sandbox or authorization to execute code is provided.

Kirtus Justus · [MIT license](LICENSE) · [Scarlett artwork](design/README.md) · [AI acknowledgements](ACKNOWLEDGEMENTS.md)
