# Four input columns and one absorbing state

[Proof](../proof/lean/Splendida/FourColumns.lean) · [Literal ER01 example](../proof/lean/tests/FourColumns.lean) · [First-fault rule](first-fault.md)

Four live states, four active input bytes and five possible destinations
per cell specify 5¹⁶ labelled transition matrices. Other input bytes go
to an absorbing fifth state. A transition emits exactly when it first
enters that state. The question is whether one uniform ER01 rule sequence
can implement **every** matrix in this family without a separate data read.

## Encoding

Map live states to 0–3 and the sink to 255. Use two 32-bit immediate fields.

- In `bits`, bit 8x+q is set for a live successor at live state q and
  active input x. The bit at 8x+7 is always clear.
- In `word`, nibble q+4i for i in {0,1} holds two destinations for
  columns i and i+2. Store the first destination in the lower two bits
  and the second with its two bits exchanged in the upper pair. A
  destination of 4 contributes placeholder zero to its own pair. No
  source row is stored for state 255.

`layout` constructs fields of the required width for an arbitrary matrix.
Evaluate the window **before** modifying q. It returns a miss on all
out-of-window bytes and on state 255 because its low index is 7. Negating
this bit makes the mask X either 0 or 255. A periodic tag produces
Y = q OR (4 times (x mod 4)). A live tag is at most 15 for every byte.
The old sink always has tag 255. Thus unsigned Y < X emits on precisely
a new fault.

Select nibble Y mod 8. Mask by 3 if Y ≤ 7 and by 12 otherwise, giving
V. Index the final replacement by `(V XOR [V > 7]) mod 8`. Its entries
are 0, 1, 2, 3, 2, 3, 0, 0.

| V | 0 | 1 | 2 | 3 | 4 | 8 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Index | 0 | 1 | 2 | 3 | 4 | 1 | 5 |
| Value | 0 | 1 | 2 | 3 | 2 | 1 | 3 |

The collision at index 1 is intentional. Both routes need the same value.
Finally OR in X. This last step is essential even for the old sink.
For example, byte 63 has the same tag as byte 3 but must fail. A check
performed on the tag alone would lose the distinction.

## What is established

`wellTyped` concerns the 16 modeled rules. `agrees` proves one-step
agreement under the field layout. `run` gives equality of the encoded
final state and count for every start and finite byte list. `conforms`
connects the step to the representation check. These are parametric
arguments. No enumeration of 5¹⁶ programs is claimed.

The [test](../proof/lean/tests/FourColumns.lean) binds one interlock
matrix to a specific 179-byte body, both ABI envelopes, its explicit
map and its parsed FT01 table. The same policy can have a shorter
implementation. The generic proof concerns the rule sequence, not the
correctness of a generator, an optimizer, a decoder on arbitrary bytes,
or a processor. Each delivered image still requires receiver checks.
