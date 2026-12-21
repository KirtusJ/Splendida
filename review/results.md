# SP01 · First working baseline

## Reproduction

From the repository root with a Rust toolchain and Python 3.11 or newer for the process tests, run

```sh
cargo build --release --locked --offline
cargo test --locked --offline
python3 -IBSO tests/fixture.py --exe target/release/splendida
```

On Windows add `.exe` to the executable path and use the installed Python command. The [workflow](../.github/workflows/check.yml) copies only the manifests and `src` into a new directory for the standalone build. Python is used for process tests only. An independent Windows run restricted PATH to the Rust distribution and Windows system directories and verified that neither Lean nor Lake was discoverable. The Rust CLI built and passed the fixtures. The [Emperor desktop caller](https://github.com/KirtusJ/Emperor/tree/main/bindings/rust) accepted a matching snapshot and retained its contents through an edit.

For the optional [Lean route](../proof/lean/README.md), build that project first. From the repository root use these commands in a binary-safe shell.

```sh
python3 -IBSO tests/fixture.py --exe proof/lean/.lake/build/bin/splendida-lean
python3 -IBSO tests/fixture.py --kernel
work=$(mktemp -d) || exit 2
cargo run --release --offline --locked --example sweep > "$work/cases"
(cd proof/lean && lake build sweep && .lake/build/bin/sweep "$work/cases")
```

On hosts that translate redirected output, generate the temporary records with a binary pipe. Only use the trusted local generator. The comparison tool reads its entire test file into memory.

## Results

| Check | Outcome and scope |
|---|---|
| [Fixed cases](../tests/cases.tsv) before implementation | 14 admitted, 10 semantic counterexamples, 11 outside the grammar. Both compiled paths returned the expected status and bytes. |
| [Exact replay](../tests/replay.tsv) | Six comparisons, including two individually valid but different programs. No substitution could reuse a success response. |
| Binary transport | NUL, newline, carriage return and Ctrl-Z survived. Unknown version, joined requests, invalid length, empty and surplus input were rejected. Extra command arguments produced an invocation error in the compiled tools. |
| Optional kernel | The same 35 fixtures and six framing controls passed their expected proof or rejection cases. A rejection here supplies no diagnosis. |
| Batch comparison | Of 203,912 rows, both implementations agreed on 68 admitted, 52,644 mismatches and 151,200 unsupported inputs. Changing the first reported status to unsupported triggered a disagreement at row zero. |
| Independent target controls | [Emperor CPU study](https://github.com/KirtusJ/Emperor/blob/5c1afeff8b60e3f46d7ea28cad057acdcb717f1f/languages/x86-64/processor.md) tested fixed local sequences. No submitted bytes were invoked. |

[The batch generator](../examples/sweep.rs) visits the 68 spellings generated for 16 selected bounds. It changes the limit, every byte to every other value, every proper prefix and every one-byte extension. The test includes repeated strings. [The independent evaluator](../proof/lean/Sweep.lean) checks each status and exact disagreement, including the counterexample input. A 29-byte test row contains a one-byte request length, 21 reserved bytes for the request and seven bytes for status and optional diagnostic. The test records are disposable. They do not add an external protocol.

The generator can miss spellings it never produced. Separate preselected fixtures and the grammar proof address different parts of that risk. Agreement on every generated row would still allow a shared modeling error. This is differential testing. It establishes no formal correspondence between the Rust implementation and the Lean definitions.

## Decisions and open questions

We rejected a portable list of claimed rule IDs for this fragment. There are at most six possible encodings for the requested goal, and checking the proposed derivation would repeat the inexpensive search. A concrete counterexample is useful additional information. We have not measured whether it improves repair rates.

Proof search is specialized. SP01 is language-neutral as a binary interface, with one target and one property currently implemented. Changes to target semantics require another profile. We have no evidence that the same mechanism will scale to memory, loops or concurrency. No general-purpose proof calculus, executable verification or speed advantage is claimed.

## Baselines

- [Contract and independent controls](https://github.com/KirtusJ/Splendida/commit/354a594f18bc194d5f0bda475753f452eb8d8580)
- [Optional Lean byte and return model](https://github.com/KirtusJ/Splendida/commit/dc0a15c1a721e08f1dbb5d385bc736f881c5adf5)
- [Standalone proof search](https://github.com/KirtusJ/Splendida/commit/80512377fda259083c9ed6301a796604dbb14a1b)
- [Differential review and error handling](https://github.com/KirtusJ/Splendida/commit/b3642c619ac6deadcf7a56fdaac8b29564217c79)
