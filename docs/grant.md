# Service within three arbitrations

The [Lean model](../proof/lean/Splendida/Grant.lean) proves a bound for
three jobs sharing one logical grant. A job that requests at three
consecutive arbitrations wins at least once in that window, provided the
two cursor updates between them are preserved.

## Rule and premises

Number jobs and the arbitration cursor `next` from 0 through 2. At each
arbitration a job requests exactly when it is awake and its current note
is nonzero. The search starts at `next` and checks the three jobs in
circular order. The first requester wins. Its external grant is the job
index plus one, its pitch is its current note and the new cursor is the
index after the winner, wrapping from 2 to 0. An empty search returns
grant and pitch zero and leaves the cursor unchanged.

`Held` requires the target's request at samples n, n+1 and n+2. Its
nonzero pitch may change. Other jobs can change their requests arbitrarily.
`Handoff` requires the cursor at the next arbitration to equal the one
produced by the current arbitration. The initial cursor can be any job.
Only the two handoffs inside this window are needed.

## Bound and counterexamples

`decreases` proves that each missed request strictly reduces the number of
positions before the target in the circular search. That number starts
at 0, 1 or 2. The theorem `within_three` gives a winning offset bounded by
the initial distance. The theorem `recurring` gives the one-based grant and
current pitch somewhere in every three-sample window of an ongoing
sequence with a continuous request and correct handoffs.

The [kernel tests](../proof/lean/tests/Grant.lean) use zero-based job
indices in the following examples.

| Situation | Winners | Consequence for job 2 |
|---|---|---|
| All request from cursor 0 | 0, 1, 2 | The third arbitration can be necessary. |
| All request, cursor restored to 0 before the third arbitration | 0, 1, 0 | One broken handoff can invalidate the bound. |
| All request, cursor reset to 0 every time | 0 forever | Continuous demand alone gives no guarantee. |
| Start at 1, alternate all requesting with only job 0 requesting | 1, 0, 1, 0, … | Job 2 requests at every even arbitration and never wins, despite correct handoffs. |

The proof counts arbitration decisions. Starting playback, a manual step
or a timer-driven step can supply a sample. The proof assumes neither a
rate nor eventual progress of the event source. A latched grant can be
inaudible while paused or muted. Restoring saved state can break a
handoff. There is no claim about elapsed time, physical sound, interrupt
handling, or equivalence to executable code.

## Check with Lean 4.19.0

From the Splendida root, run

```sh
cd proof/lean
lake build Splendida.Grant
lake env lean -DwarningAsError=true -s 64000 tests/Grant.lean
```
