# Recognizing an additive fold

Suppose a transition table has `r` states numbered from 0 to `r−1`. For a starting state `s`, a reader reports final state `q` and event count `c`. Can the reader compute both by adding an independent contribution for each byte?

[The standalone checker](../src/fold/additive.rs) takes a parsed FT01 policy. It derives an array of 256 unsigned weights or reports the first failed equation in state order, then byte order. It allocates no heap and requires no proof file.

```rust
use splendida::fold::{additive, Table};

let bytes = b"FT01\x00\x00\x00\x00\xff\x00\x01";
let table = Table::parse(bytes).unwrap();
let proof = additive::check(&table).unwrap();
assert_eq!(proof.weights()[0], 0);
assert_eq!(proof.weights()[255], 1);
```

## Criterion

Read each transition `(next, event)` as the natural number `D(s,b) = next + r × event`. Zero fixes the only possible weight `w(b) = D(0,b)`. Check the equation

```text
D(s,b) = s + w(b)
```

for every state and byte. On success, compute `z = s + sum(w(b))` over the input. The result is `q = z mod r` and `c = floor(z/r)`. The highest state forces `w(b) ≤ r`. A full-radix weight emits on every step and preserves the state. The standalone representation uses 16 bits to include 256.

[The Lean proof](../proof/lean/Splendida/Additive.lean) uses a singleton input for necessity and induction for sufficiency. It also establishes uniqueness, the weight bound and the 35-bit budget for eight states on an input shorter than 2³² bytes. These arguments apply to the logical step function. The compiled Rust checker and CPU require their own evidence.

A different question arises if only one seed is allowed. A two-state policy that always resets to zero without emitting passes from seed zero with all weights zero. State one refutes the unrestricted claim. [The fixed-seed test](../proof/lean/tests/Additive.lean) proves the exact replacement condition on reachable states and checks this example. The Rust checker deliberately tests every seed.

## Limits and replay

The equation concerns this numbering of the states, with the outgoing state and total event count as observations. It gives no license to discard event positions when positions matter. An independent policy-to-image check is required for native code. A host optimization must also honor the caller's memory-access and disclosure requirements.

The reduction uses standard associative summation. [Blelloch's treatment of prefix sums](https://www.cs.cmu.edu/afs/cs.cmu.edu/project/scandal/public/papers/CMU-CS-90-190.html) gives the background. The finite test here identifies when this choice of representation admits that reduction.

From the project root run `cargo test --offline --locked --test additive`. For the optional proofs run the following in `proof/lean`.

```sh
lake build Splendida.Additive
lake env lean -DwarningAsError=true tests/Additive.lean
```
