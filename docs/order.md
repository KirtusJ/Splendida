# Exact polynomial claims over integers and reals

[Run the examples](../examples/order/README.md) · [Rules in Rust](../src/order.rs) · [Search](../src/bin/order/search.rs) · [Evidence and timing](../review/order.md)

Splendida can check a supplied derivation, find a bounded derivation or return a point that refutes a claim. Its standalone arithmetic rules have no instruction-set assumptions. They can express, for example, the inequality that keeps two ranges of output slots disjoint. Translating an implementation into that inequality is a separate task.

### A first claim

Build with stable Rust and Cargo. No network, library packages, solver service or Lean installation is required. Run at the repository root.

```sh
cargo build --release --offline --locked --bin splendida-order
tool=target/release/splendida-order
"$tool" show examples/order/absorb.spo1
"$tool" solve examples/order/absorb.spo1 > local.spe1
"$tool" check examples/order/absorb.spo1 local.spe1
```

On Windows the executable ends in `.exe`. Use a byte-preserving pipe or file redirection. Save inputs as ASCII with LF endings. The full claim sent to `check` is chosen by the receiver. Never recover the expected claim from an untrusted proof.

[This claim](../examples/order/absorb.spo1) asks if three conditions imply a bound on a rate. With every expression compared to zero, it reads

| Line | Meaning |
| --- | --- |
| 0 | 2 growth + 2 flux − rate − 2 diss ≥ 0 |
| 1 | diss + 2 rem − 2 flux ≥ 0 |
| 2 | diss ≥ 0 |
| goal | 2 growth + 2 rem − rate ≥ 0 |

The three left sides sum to the last. [The proof](../examples/order/absorb.spe1) records that sum as three `term` lines. The `at` point verifies joint feasibility. It cannot, by itself, establish this universal implication.

### Input formats

All documents use printable ASCII, one space between tokens, no leading or trailing spaces, no blank lines, and one final LF. There are no comments, embedded directives or external names. The maximum statement length is 4,096 bytes. The maximum evidence length including the statement is 16,384 bytes.

**SPO1** starts with `SPO1 Z x y` for integer variables or `SPO1 R x y` for real variables. Use 1 to 8 distinct variable names of 1 to 24 lowercase ASCII letters. Up to eight lines of premises follow. Each has a sign `eq`, `ge` or `gt` followed by a postfix expression. The last line is `goal SIGN EXPR`. All variables are universally quantified over the same domain. Each sign compares its expression with zero.

Expressions consist of declared variables, decimal integer literals and binary `+`, `-` or `*`. Write zero as `0`. Negative literals have a single minus sign. Positive signs, leading zeroes and negative zero are invalid. For example, `a b - c *` is (a − b)c. Intermediate values are mathematical integers or reals. The receiver's finite bounds restrict which calculations it can finish. They never introduce modular arithmetic.

**SPE1** begins with the line `SPE1`, then the exact bytes of the receiver's SPO1 statement. Next come `at V...` with one integer per variable in declaration order, and `scale W` with a strictly positive integer W. A sum of up to 64 lines follows. References I are zero-based indices into the premises only. Weights W on lines are strictly positive integers. The empty sum is zero.

When the checker reaches a reference, it must be a single digit naming an existing premise. An invalid reference or nonpositive weight (including the scale) gives `Syntax` even if its magnitude exceeds i128. A well-formed positive weight, point coordinate or expression literal that exceeds the signed i128 range gives an `Integer` limit. Earlier failures, including document size limits, still take precedence.

| Line | Contribution | Guarantees |
| --- | --- | --- |
| `term W I...` | W times the product of zero to eight premise expressions, repetition allowed | Nonnegative. Strict when every factor has sign `gt`, including the empty product 1 |
| `square W EXPR` | W times the square of EXPR | Nonnegative |
| `weighted W I EXPR` | W times premise I times the square | Nonnegative |
| `ideal I EXPR` | Premise I times EXPR, of either sign | Zero. Premise I must have sign `eq` |

The normalized sum must equal W from `scale` times the normalized goal, coefficient by coefficient. Equality goals admit only `ideal` lines. A strict goal requires at least one strict `term`. A positive multiple of zero is zero, and division by the positive scale preserves order. Together with the sign of each summand this proves the implication over either domain. A weak premise might be positive on every feasible input and a square might never vanish. These facts require evidence the rule does not infer.

**SPX1** begins with the line `SPX1`, the exact SPO1 bytes and the `at V...` line only. The point must meet all premises and violate the goal. An integer assignment embeds exactly into the reals. A counterexample outside the integers cannot be represented this way. Likewise `2x = 1` has real solutions but no integral feasibility point. Even a true implication with that premise cannot have an SPE1 proof. The receiver rejects vacuous proofs and makes no claim of completeness.

### Receiver and producer boundaries

The receiver evaluates the point in original operand order. Separately it normalizes each expression into a sparse polynomial with signed checked i128 coefficients. The keys are powers in declaration order, four bits per variable starting at the low end. Each product checks total degree at most eight **before** adding packed exponent vectors. Thus every lane sum is at most eight and no carry can alter the adjacent exponent. Insertion merges equal keys, removes zero coefficients and maintains increasing order. Polynomial addition, multiplication and scaling preserve ordinary evaluation by distributivity. Induction on the postfix evaluation gives the represented expression. This is an argument about the algorithm. A mechanical refinement proof for the Rust implementation remains open.

The checking workspace holds 16 expression slots, nine normalized clauses and three scratch polynomials. Default capacity is 64 monomials per polynomial, including transient insertions. A product is accumulated in ascending left-key then ascending right-key order. Up to 262,144 pairs of monomials may be multiplied per check. A limit on checked arithmetic, capacity or work gives no verdict. An identity that cancels large intermediate terms can exceed these limits. The mathematical domain remains unchanged.

The hosted producer searches simple integer assignments, using hypotheses to order variables and exact affine boundaries to propose values. It tries the small interval first and can widen a penultimate variable in a sparse equality problem. Each pass has a budget of 8,192 candidate-coordinate visits. It can recover an exact lexicographic square, including some squares modulo one equality. Otherwise it assembles a finite collection of premise products, variable squares, pair sums and differences, weighted squares and equality multiples. A fraction-free phase-I simplex search seeks nonnegative weights. Strict goals allow the target to be rescaled and require positive mass on strict atoms. Each tableau is capped at 192 rows, 1,024 columns, 256 pivot rounds and 4,000,000 charged cells. Search failure and arithmetic exhaustion are inconclusive. Every proposed answer is checked from its original bytes before emission.

This separation follows established work on [checking polynomial certificates](https://www.cl.cam.ac.uk/~jrh13/papers/sos.pdf) and on [separating a linear arithmetic oracle from proof checking](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/Linarith/Frontend.html). The pivot order takes inspiration from [Bland's index rule](https://people.ohio.edu/melkonia/math4620/bland.pdf). Neither method's completeness or implementation guarantees transfer to this bounded subset.

### Calling the checker

```rust
use splendida::order::{Verdict, Workspace};

let claim = b"SPO1 Z x\ngoal ge x x *\n";
let proof = b"SPE1\nSPO1 Z x\ngoal ge x x *\nat 0\nscale 1\nsquare 1 x\n";
let mut scratch = Workspace::<64>::new();
let receipt = scratch.check(claim, proof).unwrap();
assert_eq!(receipt.statement(), claim);
assert_eq!(receipt.evidence(), proof);
assert_eq!(receipt.report().verdict, Verdict::Proved);
```

The receipt borrows both byte strings. A copied diagnostic report cannot establish a binding later. Keep both inputs for replay. `used_mask` marks syntactic references, with bit zero denoting premise 0. A zero contribution can still reference a premise. This mask says nothing about necessity.

`show CLAIM` prints authoritative bytes and a derived infix reading. A successful display only means the expression was read. `solve CLAIM` prints raw evidence for either definite verdict. `check CLAIM EVIDENCE` prints the statement, reading, accepted derivation or counterexample, and diagnostic status. Use regular files or supply `-` for one stdin operand. The invocation `check - -` fails before reading stdin. Check the exit code as well as the output.

| Exit | Interpretation |
| --- | --- |
| 0 | Proved, or successful display for `show` |
| 1 | Invalid document, rejected derivation, invocation or internal failure |
| 2 | Refuted by a checked assignment |
| 3 | Inconclusive within the available limits |

For automated use, handle a legitimate refutation explicitly. Avoid absorbing a failed check into a successful shell pipeline.

```sh
rc=0
"$tool" solve examples/order/edge-alpha.spo1 > answer.bin || rc=$?
case "$rc" in
  0) echo "Proof returned" ;;
  2) echo "Counterexample returned" ;;
  3) echo "No conclusion" >&2; exit 3 ;;
  *) echo "Call failed" >&2; exit 1 ;;
esac
```

### Concurrent checking

`batch WORKERS` validates the worker count (1 through 32) before reading stdin. It reads one SPB1 packet of up to 32 MiB. All lengths are unsigned little-endian 32-bit byte counts. The four bytes `SPB1` precede a job count from 1 through 16,384. Each job contains two lengths, statement then evidence, followed by precisely those byte strings in order. The caller supplies the trusted sequence of expected statements. The batch format confers no authenticity. Trailing data, truncated jobs and excessive lengths fail before scheduling. Invalid invocations and framing errors exit with status 1, write a diagnostic to stderr and leave stdout empty.

Each of 1 through 32 requested workers can handle a contiguous subset of rows. Each worker has a private workspace, a requested 1 MiB thread stack and exclusive output slots. Scheduling may create fewer workers than requested. All started workers must join before reporting. Each output line starts with the original zero-based index and a status. The summary exit precedence is 1, 3, 2, 0. Process every row and check the row count. Reordering input changes its indices.

A worker launch failure or caught worker unwind discards the batch. Release builds use abort-on-panic. Host termination, resource failure and I/O interruption can still prevent a complete response. No promise of crash-atomic output, cancellation, constant time or protection from a faulty host is made. The serial kernel uses neither the scheduler nor its standard library.
