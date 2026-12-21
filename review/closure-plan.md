# A finite invariant checker

The first profile determines a number from a short function. Its proof uses a straight-line instruction model. A different question is whether an invariant holds at every reachable state of a system that can loop. Try a standalone, allocation-free rule for this second problem. Keep instruction decoding, state abstraction and hardware assumptions outside that rule.

## Target

A receiver supplies an initial abstract state and a fixed, total inspection function. At each abstract state the function either reports a local violation or declares a legitimate stop, one next state or both possible successors. A candidate lists a finite set of states. Accept only if the initial state occurs, every listed state passes local inspection and every required successor occurs. This should imply that every state reachable in any finite number of steps passes inspection. Cycles need no argument about termination.

The search for a candidate may run out of storage. That outcome must differ from a local violation. A rejected list may include an irrelevant bad state. Its rejection need not refute safety of the initial state. A local violation in an overapproximation need not be feasible in the actual system. The checker assumes well-behaved equality, a stable transition function and coverage of all relevant behaviors. The receiver is responsible for these assumptions.

## Checks before adoption

* Enumerate small transition systems and candidate lists. Compare against a different representation of both set closure and reachability. Include loops, a fork with a single bad branch, explicit termination, missing initial and successor states, duplicates, unrelated states, and exact or insufficient storage.
* Require an independent mathematical justification of reachability and a clear account of what is needed to transfer the result to a concrete execution. Give an example of failed transfer. Preserve a build that uses neither Lean nor a dynamic allocator.
* Try the interface with an independently specified binary consumer. Compare actual cost with direct inspection. If the design couples the proof assistant to one architecture, hides which semantics it checks or adds no useful evidence over the simpler procedure, reconsider it.

The comparison draws on the separation of policy, producer and checker in [Necula's proof-carrying code](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf). This exercise tests a finite invariant under caller-supplied semantics. It does not claim foundational verification of any processor, host or executable.
