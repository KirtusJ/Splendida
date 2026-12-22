# Changing a policy while keeping earlier events

[PrefixChange.lean](Splendida/PrefixChange.lean) gives a sufficient check for
replacing one deterministic byte transducer with another after a finite
prefix. The new policy may behave differently on future bytes. The claim
is that it would have emitted the same bit at **every earlier position**.

For example, start with a CRLF counter. After the five bytes
`CR LF CR LF CR`, it has counted two pairs and is waiting for LF. Only two
distinct transitions have occurred. A policy that also counts CR followed
by `!` agrees on both. On the next byte `!` the new total is three. The old
policy would have left it at two. Moving the same change past that byte
fails the check.

## Saved data and rule

Keep the logical endpoint, exact count and set of distinct pairs
`(state before the byte, input byte)`. Start with an empty set. On every
committed chunk, `track` extends it from the current logical state.
`track_append`, `track_nodup` and `mem_track` relate this incremental list
to the actual transitions of the replay. Repeated visits add no entries.

Let `m` be a partial function on old states. `check` requires the old reset
to map to the new reset. For every recorded pair `(a,x)`, write
`old(a,x) = (a', event)`. The check requires both mappings to exist and

```text
new(m(a), x) = (m(a'), event)
```

An endpoint reached by the last byte needs a mapping even when no
transition leaves it. Untouched states can remain undefined. Several old
states can map to one new state. No condition is imposed on any other edge.

`migrate` takes the two policies, map, resets and saved data. It needs no
original input. On success it returns the mapped state, unchanged count
and projected set of pairs. The projection keeps the byte, maps the source
state and removes duplicates caused by merges. A failed check or missing
endpoint returns `none`.

## What the proof covers

* `transfer` preserves the entire Boolean trace, mapped endpoint and exact
  [Fold](Splendida/Fold.lean) count. It also proves the projected edge list
  equals the one the new policy would have built from reset.
* `migrate_spec` identifies the complete returned checkpoint. `compose`
  proves the composition of two accepted partial maps passes on the
  original set when the second check uses the projected set.
* `resume` allows any suffix. Retain the old prefix's trace and count,
  process the suffix under the new policy, and extend the projected set.
  All three results and the final state agree with running the new policy
  from reset on the concatenation.
* `all_cuts` characterizes acceptance for a **fixed map**. Every event
  must agree, and at every cut the old state must map to the new state.
  The cuts include reset and the endpoint.

This rule can refuse a change even though the historical events agree.
In `needs_split` the old state is constant and the new state visits
`false, true, false`. Both event bits are false. No function on the single
old state can match all three cuts. Rejection does not prove that replay
or a richer history would fail.

The saved data must come from the same committed prefix, old policy and
reset. In `displaced`, two policies have equal totals but emit at different
positions. A forged empty set passes when the real set rejects. The proof
assumes the association between history and stream is maintained. It covers
mathematical states and natural counts, leaving implementation details such
as history storage, counter limits, concurrency and native code outside
its scope.

## Check locally

Use Lean 4.19.0 from `proof/lean`. The [tests](tests/PrefixChange.lean) also
cover an empty history, a missing destination, a partial many-to-one map
and a second change using only the projected set.

```sh
lake build Splendida.PrefixChange Splendida.Adjacent
lake env lean -DwarningAsError=true -s 64000 tests/PrefixChange.lean
```
