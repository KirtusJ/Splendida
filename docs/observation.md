# When two stream processors agree on every count

A search failure for a [state representation](fold.md) is ambiguous. The code may be wrong. Equally, a compiled function may retain private state unrelated to the count. This study asks for an explicit witness of a difference or a certificate of equality on **all byte strings starting at zero**. It must never produce an authorization to exchange a saved state. A caller can carry each implementation's own saved state between chunks.

## Claims, in decreasing order of strength

1. An SF01 check requires an injective map of all receiver states, taking zero to zero and preserving transitions and emissions. It covers receiver states that no run from zero reaches.
2. SC01 relates live states with the same class number. Each byte must cause equal events and leave related states. This accepts duplicate private states and can ignore unreachable ones. The start states must be related. Induction gives equal exact counts on every string, including every prefix. Subtract adjacent prefix counts to recover the equality of events at every position.
3. SD01 exhibits a byte string with an event difference on its **last** byte and equal earlier events. Accumulated counts therefore differ by one. This refutes both universal claims. Failure of a particular certificate alone refutes neither.

For example, a receiver counts zero bytes and stays in state zero. An implementation that counts the same way and changes its state byte to 1 on the first input agrees on every count. No SF01 map can send the receiver's self-loop to that transition. Conversely, agreement of all one-byte counts from zero can hide a difference on the second byte.

## Format fixed for this experiment

The caller fixes a trusted FT01 table and one complete EF01 image with ABI 1 (System V) or 2 (Windows). They are separate inputs. The two evidence tags below are distinct from SF01. All fields are bytes. The receiver must recheck the certificate on the exact inputs of interest.

* **SC01** consists of the four ASCII tag bytes, ABI, largest abstract state, number of active abstract states minus one, number of active register bytes minus one, then the two lists in that order. Each list uses strictly increasing pairs `(state, class)` ordered by state. Unlisted states are inactive. Both lists start with `(0, 0)`. Each class must occur on both sides and be named by the smallest active abstract state in that class. No more than 1,032 bytes.
* **SD01** consists of the four ASCII tag bytes, ABI and the distinguishing string without a length or terminator. Length 1 through the number of abstract states plus 255. No more than 516 bytes overall. A nonminimal certificate can still prove a difference if the first mismatch is on its final byte.

The equality checker can compare every listed state's row with the row of the abstract state naming its class. Require every successor to be listed. Compare both event and successor class on all 256 inputs. This avoids a cross product. The difference checker can replay the submitted word directly. Neither requires proof search.

## Construction and cost questions

Search pairs from both zero states. Merge their separate state names using a disjoint-set forest. Keep a queue of pairs that actually merge different classes and remember the input predecessor of every queued pair. For each such pair inspect the two rows. A mismatched bit yields an input along the predecessor chain. Otherwise merge the successors. The queue contains at most the total number of vertices minus one pairs. If the queue drains, all edges used to generate a class respect outputs and lead into common classes. These properties extend along the undirected paths of generating edges. Every class used by the queue meets both sides, and every successor of a live vertex is live. Recheck all generated evidence independently. No optimality claim about witness length is needed.

The comparison adapts the list-merging idea of [Hopcroft and Karp, TR 71-114](https://ecommons.cornell.edu/entities/publication/aa8cfe15-dcea-4be5-ae03-359120f548ea) to total transducers with transition outputs. [AutomataLib](https://github.com/LearnLib/automatalib) offers mature automata and separation algorithms. The question here is whether a small standalone receiver can support distinct, replayable claims on exact machine-code inputs. The underlying approach is established.

## Acceptance plan

Before claiming usefulness, require examples where SF01 fails but SC01 holds, a well-typed wrong scanner with a checked SD01 witness, malformed and altered certificates, the largest positive relation, long delayed mismatch and comparisons to direct exploration of reachable pairs. Check separately whether an optional Lean path covers the literal inputs. No new acceptance rule may replace SF01 at an existing call site. No certification of third-party machine code or processor behavior is intended.
