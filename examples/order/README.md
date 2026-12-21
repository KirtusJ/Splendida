# Arithmetic examples

[Command line and calculus](../../docs/order.md) · [Replay and measurements](../../review/order.md)

Each `.spo1` file is a receiver's statement. Adjacent `.spe1` proofs and `.spx1` counterexamples are demonstration inputs. Read the statement before relying on the answer. The search command reads only the statement. Files under [limits](limits/) preserve the distinction between finding evidence and verifying it.

### Research examples

These are manual translations of individual claims. No Lean parser, tactic evaluator or theorem importer participates in the standalone check.

| Source | Statements | What was transferred |
| --- | --- | --- |
| [ExposureContrast.lean](https://github.com/KirtusJ/From-Prephysical-Hypotheses-to-Physical-Models/blob/c4a3b314c081640463c177d93b62db3d65b98f4a/candidates/composition_record/ExposureContrast.lean) | [stationary](stationary.spo1), [marked](marked.spo1), [drift](drift.spo1), [deadline](deadline.spo1), [denominator](denominator.spo1) | Expand `staticTwoTick` and `deadlineNumerator` where used. Subtract the right side for `staticSquare`, `markedTerm`, `staticDrift` and `deadlineSquare`. Retain all sign hypotheses in `deadlineDenominator`. |
| Same source | [nonnegative](nonnegative.spo1), [coincident](coincident.spo1), [different](different.spo1), [edge-equality](edge-equality.spo1), [weighted](weighted.spo1) | Parts and variants of the square argument. The strictly ordered branch covers a > b. Equality at a = b refutes strictness under a ≥ b. The full biconditional and its case split remain outside these single sequents. |
| [ContactBus.lean](https://github.com/KirtusJ/From-Prephysical-Hypotheses-to-Physical-Models/blob/c4a3b314c081640463c177d93b62db3d65b98f4a/candidates/composition_record/ContactBus.lean) | [signal](signal.spo1), [threshold](threshold.spo1) | Expand the four Boolean indices of `balanced_signal` as below. Under the separately supplied scaled signal −2 and white-noise value 12, `threshold` proves −2b + 12w = 2(7w − b − w). Multiplying by 2 preserves sign. |
| [PressureFlux.lean](https://github.com/KirtusJ/Millennium-Prize-Problems/blob/a7651cd942ff79f9c4917fe325eea281649f64b3/navier-stokes/pressure-flux/PressureFlux.lean) | [absorb](absorb.spo1), [comparison](comparison.spo1), [edge-comparison](edge-comparison.spo1) | Clear the two positive constant denominators in `absorb`. For `noUniformComparison`, assume the unit reductions 3 and 2A + 3, choose A = 2C and check the strict gap for C ≥ 0. The rival A = C fails. Real powers, unit reductions, and the original existential introduction are outside the translation. |

For the signal, enumerate the row and column in order 00, 01, 10, 11. The scaled witness entries derived from the supplied matrix definition are

```text
 9 -3 -3 -1
-3  1 -1  1
-3 -1  1  1
-1  1  1  1
```

Use x exactly where membership in the singleton 11 differs between row and column, and n elsewhere. The transposition in the trace leaves this mask unchanged. The six cross terms sum to 2x. The other ten sum to −2n. Splendida checks the resulting polynomial. The mapping from Boolean functions to this list remains an external obligation.

A separate [square-root and minimum estimate](https://github.com/KirtusJ/Millennium-Prize-Problems/blob/a7651cd942ff79f9c4917fe325eea281649f64b3/yang-mills/z4/reviews/r7-wild/child/KBound.lean) was deliberately left outside this calculus. Algebra after a manual rewrite could be checked separately. That would leave the rewrite itself open.

### Perturbations and applications

| Statements | Claim and limit |
| --- | --- |
| [absorb-alpha](absorb-alpha.spo1), [absorb-strict](absorb-strict.spo1), [edge-alpha](edge-alpha.spo1), [edge-diss](edge-diss.spo1) | Substitute flux ≤ α diss + rem. The leftover term is 2 diss (1 − α). Strict positivity needs both signs in this sufficient argument. Relax either and an admissible equality case exists. |
| [scaled](scaled.spo1) | 2x ≥ 0 implies x ≥ 0. The positive scale avoids fractional multipliers. |
| [reservation](reservation.spo1), [edge-start](edge-start.spo1) | In a balanced partition n = pq + r, take i < r ≤ j. Worker i emits at most c ≤ q + 1 entries from i(q + 1). Worker j starts at jq + r. With n = 11, p = 3, r = 2, i = 1 and j = 2, dropping r would put the last start at 6 while the preceding interval ends at 8. This covers the mixed-length case in slot units. Pointer validity, worker order, and writes are separate. |
| [springs](springs.spo1) | For positive a, b, k and k(a + b) = ab the static energy difference, after scaling, is (ax − (a + b)y)² modulo the equality. This does not imply a dynamical stability law. |
| [power](power.spo1) | Three nonnegative values with sum greater than 3t for t > 0 have sum of cubes greater than 3t³. A cubic cost law is a premise of a possible application. |
| [batches](batches.spo1) | Batches of 17 and 23 units can total 1,997 with production totals differing by 111. A proposed minimum gap of 120 fails. |
| [smooth-eight](smooth-eight.spo1), [edge-nine](edge-nine.spo1) | Test an explicit four-sample interpolation inequality. The margin is 8(c − b) − (b − a) + 2(d − c). Replacing the factor-eight slope constraint with nine allows a negative margin. No guarantee at other interpolation positions follows. |

### Evidence beyond the current producer

[Coupled constraints](limits/coupled.spo1) use an equality multiplier and several independently chosen affine squares. [The product constraint](limits/edge-product.spo1) has a sparse integer counterexample (14, 18, 12, 21, 27). Both can be checked with supplied evidence.

```sh
tool=target/release/splendida-order
"$tool" check examples/order/limits/coupled.spo1 examples/order/limits/coupled.spe1
"$tool" check examples/order/limits/edge-product.spo1 examples/order/limits/edge-product.spx1
```

The last command should exit 2, the checked-refutation code.
