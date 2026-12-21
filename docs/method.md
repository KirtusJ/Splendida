# What is proved in the first profile?

## Goal

For every input in the low 32 bits of RDI, the full result in RAX is 1 if the unsigned value is at most the caller's u32 limit and 0 otherwise. Assume 64-bit mode, stable code, uninterrupted straight-line execution and an ordinary near return. The body may change arithmetic flags. The model leaves memory and all other general registers unchanged except for the normal advance of RSP by eight and the transfer of control to the return address.

## Finite proof search

Each of the three [literal forms](https://github.com/KirtusJ/Emperor/tree/main/languages/x86-64) contains a comparison with an immediate c. Its short form sign-extends an eight-bit operand. Let the domain size be N = 2³². For a strict comparison the exclusive cutoff is c. For an inclusive comparison it is c + 1, computed without wrapping. The result equals 1 exactly below this cutoff. The borrow and negate form works because subtracting the same incoming EAX twice with borrow gives minus the borrow modulo N.

The requested cutoff is k + 1. Equality of these two numbers suffices for equality on all inputs. If they differ, the smaller cutoff is strictly below N, hence representable as a u32. It belongs to only one accepted set. Every smaller input belongs to both. This gives the **least counterexample**, including the case of an empty or universal set.

The [standalone implementation](../src/sp01.rs) checks the whole encoding and computes the implied cutoff from the program. For a positive result it separately constructs eligible encodings from the goal, checking exact equality to a unique spelling within the inferred rule. There are at most six alternatives. It never constructs the strict form of a limit of N − 1. The positive proof term is the matched rule together with the source and the goal. It is a private-constructor value in the library. Its validity depends on that implementation and the model.

This fragment needs no stored proof language. Reconstructing the derivation is cheap, and storing a second list of rule tags would require validating it against the same bytes. For a later claim requiring substantial search, compare existing formats and checkers, including [Alethe and Carcara](https://github.com/ufmg-smite/carcara), before adding an evidence format. The principle of a consumer-defined policy has a long history in [proof-carrying code](https://personal.utdallas.edu/~hamlen/Papers/necula97proofcarrying.pdf). SP01 does not claim to implement those systems.

## Limits of the machine model

One concrete EAX value must supply both operands of the self-subtraction. Two unrelated symbolic unknowns would invalidate this argument. See the [LLVM discussion of undefined values](https://llvm.org/docs/UndefinedBehavior.html) for an example of why the distinction matters. The two functions using SETcc clear EAX before the comparison, so the low-byte update leaves no uncontrolled upper result.

The model assumes valid fetch and return conditions. It does not model page tables, instruction faults, control-flow enforcement, unexpected memory aliases, stack permission checks, interrupts, timing, concurrency or side channels. Observing a normal return does not establish a valid caller. Real platform deployment would require additional reasoning. See [the source comparison with Rattle](https://github.com/KirtusJ/Emperor/blob/main/review/proof.md) for the difference between a local function contract and an executable process theorem.
