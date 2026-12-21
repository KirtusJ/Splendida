# Ordered arithmetic evidence

[Rules and calling conventions](../docs/order.md) · [Statements and scope](../examples/order/README.md)

### What a run established

The standalone executable checked all 29 supplied answers. Production from the statement alone found 20 proofs and seven counterexamples, and returned inconclusive twice. The same 29 statements must not be treated as an independent generalization sample.

| Set | Discovery before inspecting intended solutions | After development | Supplied evidence |
| --- | --- | --- | --- |
| 22 development cases | No blind claim | 22/22 | 22/22 |
| Four fresh challenges | 2/4 | 4/4 | 4/4 |
| One withdrawn challenge retained with its corrected truth label | Reported the right proof | 1/1 | 1/1 |
| Two additional unseen statements | 0/2 | No retuning | 2/2 |

The first four cases were proposed independently of the producer implementation. Their mathematical rationales were available in the same response as the statements. The results were scored by running the fixed executable on just the statements. Only the second set of two withheld solutions until after scoring. Selection was adversarial and small. There is no population accuracy estimate.

The first producer found the cubic inequality and the factor-nine overshoot. It missed the spring identity and the integer packing counterexample. New heuristics tried squares after a signed equality multiple and widened the integer grid before the last coordinate. Widening alone consumed the search budget on a pre-existing worker-range case. Trying the narrow grid first restored that case. The two subsequent misses are retained under [limits](../examples/order/limits/). One uses affine squares that the dictionary does not generally discover. The other has a sparse feasible set. Neither failure permits inferring the opposite verdict.

The [independent replay](../tests/order_replay.py) uses unbounded Python integers and sorted tuples of variable names. It rechecks positive claims and counterexamples algebraically. Its parser assumes the successful-answer grammar. It is a development reference, with no role in production or release-time proof decisions. The two original standalone research files [ContactBus](https://github.com/KirtusJ/From-Prephysical-Hypotheses-to-Physical-Models/blob/c4a3b314c081640463c177d93b62db3d65b98f4a/candidates/composition_record/ContactBus.lean) and [ExposureContrast](https://github.com/KirtusJ/From-Prephysical-Hypotheses-to-Physical-Models/blob/c4a3b314c081640463c177d93b62db3d65b98f4a/candidates/composition_record/ExposureContrast.lean) separately elaborated in Lean 4.19 with warnings treated as errors. The Mathlib sources were inspected for selected statements only. Manual translation remains a trusted step.

### Reproducibility

```sh
cargo test --offline --locked --test order --test seams --bin splendida-order
cargo test --offline --locked --release --test order --test seams --bin splendida-order
cargo build --offline --locked --release --bin splendida-order
python -IBSO tests/order_replay.py target/release/splendida-order
python -IBSO tests/order_measure.py target/release/splendida-order > local.csv
```

The mixed batch has 5,174 rows. It includes 552 proofs, 526 refutations, 4,045 expected rejections and 51 limit refusals. Bit edits target the embedded statement. Other controls alter a derivation, a length, a terminal marker or a truth condition. Entire result streams agreed with one, two, three, four and seven workers. An additional [workspace test](../src/bin/order/batch.rs) places truncated proofs next to valid ones, compares fresh and reused workspaces and reverses the order. Join failure is tested under an unwinding test build. The [capacity tests](../tests/order.rs) cover coefficient limits, exponent carries, intermediate term counts and a larger workspace that reaches the operation limit. These observations are finite checks.

### Complete process timing

Windows x86-64, Core i5-10210U, eight logical processors, GNU Rust 1.100.1, Cargo release profile. Each packet repeated the same 20 supplied proofs. Each size had one untimed single-worker reference then nine rounds, with worker counts randomly permuted inside each round. Timings include process creation, input and output pipes, parsing, allocation, thread start and join, checking, formatting and process exit. Preparation of the packet and validation of captured bytes are outside the clock. Results had to match the reference byte for byte. The test ran on a shared machine without CPU isolation.

| Rows | 1 worker median, ms | 2 workers median, ms | 4 workers median, ms | Median paired T₁/T₄ | Range of paired T₁/T₄ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | 23.107 | 22.960 | 22.712 | 0.998 | 0.851–1.156 |
| 1,280 | 32.202 | 28.618 | 25.794 | 1.282 | 1.117–1.531 |
| 12,800 | 192.741 | 129.250 | 96.382 | 2.009 | 1.689–2.311 |

[Raw measurements](order/batch-final.csv) preserve run order. A paired ratio is computed before taking its median. On this workload, larger batches benefited from concurrency and the smallest batch showed no reliable gain. A [separate measurement](order/order-speed.csv) with the single-job path on the caller's stack had much lower absolute times on the same host. Machine load and worker creation both differed. The runs cannot isolate the cost of the stack policy. This evidence concerns repeated checking, not search, fresh algebraic diversity, sustained throughput or a comparison with a different prover.
