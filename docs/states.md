# Minimum control for exact counters

How many values must a streaming counter carry between bytes if it can also read its current position and reported total? A certificate gives a lower bound. The supplied transition table gives an upper bound. Where the bounds meet, the minimum follows for this model.

The inputs are an independently selected [FT01 policy](fold.md) and an SL01 certificate. This question concerns the **policy**. Checking how a particular native program implements that policy is a [separate claim](register.md).

## Reproduce an exact result

From the repository root, run the following in a POSIX shell. Use a fresh temporary directory and binary redirects.

```sh
cargo build --release --locked --offline
s=target/release/splendida-states
d=examples/states
work=$(mktemp -d) || exit 2
"$s" prove "$d/unicode.ft01" > "$work/proposal.sl01" &&
  "$s" explain "$d/unicode.ft01" 8 < "$work/proposal.sl01" &&
  "$s" exact "$d/unicode.ft01" 8 < "$work/proposal.sl01"
```

```json
{"verified_lower_bound":8,"policy_upper_bound":8,"exact_minimum":8}
```

The example tables come from [three Emperor applications](https://github.com/KirtusJ/Emperor/tree/45d8425244b29861417676f92a3477cf600672df/languages/x86-64/fold/applications). The counts apply to every finite word started at state zero, including words ending partway through a pattern.

| Policy | History length | Suffixes | Certificate bytes | Minimum control values |
|---|---:|---:|---:|---:|
| [Completed delimiter pairs](../examples/states/blocks.ft01) | 3 | 3 | 28 | 4 |
| [Lines beginning with ASCII `From` and a space](../examples/states/mail.ft01) | 4 | 5 | 51 | 6 |
| [UTF-8 replacement decode, BOM retained](../examples/states/unicode.ft01) | 1 | 2 | 23 | 8 |

For the third row the first bytes in hexadecimal are `00 C2 E1 F1 E0 ED F0 F4`. Each prefix has already contributed one. Extending each separately with `80 80 80` and `A0 80 80` gives eight different ordered pairs of additional counts. Even a device allowed to inspect the total and offset needs at least eight control values at that point. The table realizes eight. Three bits can name those values. The conclusion places no upper bound on the number of bits in the complete device.

## Device model

After any prefix the persistent state consists of offset, control and a tally. Each transition can depend on all three and the next byte. The device is deterministic. At a fixed offset and control, **equal reports must imply equal tallies**. This includes a literal exact total. A device that keeps extra data in a hidden part of the tally, rereads input or receives a future length has a different contract.

Suppose several histories of the same length have the same reported total. If two have the same control, their entire persistent states agree. Every common suffix then gives the same report. A single suffix that distinguishes that pair contradicts the premise. The [lower bound](../proof/lean/Splendida/ControlBound.lean) only needs correctness on the histories and extensions named by the certificate. The upper bound uses the actual policy state and a natural number total.

The [converse](../proof/lean/Splendida/Feedback.lean) concerns exact correctness on **all** words. Fix a length and report. Group the corresponding histories by their entire future response function, including the empty suffix. A set of control names suffices exactly when it can give distinct names to these groups for every choice of length and report. Names can be reused elsewhere. The construction chooses a representative with the current length, name and report. Extending it by one byte gives the correct next report and name regardless of the representative. This is a classical existence argument with free deterministic access to the offset and count. It gives neither a small implementation nor a speed estimate.

This question uses the [characterizing suffixes](https://learnlib.de/automatalib/maven-site/0.5.2/apidocs/net/automatalib/util/automata/Automata.html) of finite-state testing. The additional restriction on the prefixes matters. For instance, when events toggle a bit, the parity of the total can supply that bit. Counting distinct rows alone can overstate the requirement. Ordinary [weighted automaton and transducer minimization](https://openfst.org/twiki/bin/view/FST/MinimizeDoc) uses a different interface to accumulated output.

## Binary and command contracts

SL01 is the four ASCII bytes `53 4C 30 31` in hex, followed by three unsigned bytes `n d k`. The body is exactly `n` histories of `d` bytes each, then `k` suffixes each preceded by a one-byte length. Require 1 to 16 histories, no more than the policy state count, depth 0 to 16, fewer suffixes than histories and suffix lengths 1 to 16. No padding or trailing bytes are allowed. The maximum size is 518 bytes. All histories must give the same total. The vectors of additional counts over the suffixes must be pairwise different.

| Command | Accepted result |
|---|---|
| `prove TABLE` | Emit a proposed binary certificate on stdout. Search requires at most 16 policy states. |
| `check TABLE N` | Verify at least N with the certificate on stdin. Silent success. |
| `explain TABLE N` | Same minimum requirement, then one JSON record. Missing equality is `null`. |
| `exact TABLE N` | Require both bounds equal to N. Silent success. |

The receiver supplies N as canonical ASCII decimal from 1 to 16. The Rust checker accepts the full FT01 table range. Never infer success from an empty output. Exit 0 means the requested operation succeeded, 1 means the claim was not established, 2 means format or scope refusal and 3 covers usage, I/O or internal failure. Check the status before using any result. A failed exact check need not refute the proposed minimum. The [Rust types](../src/states/mod.rs) distinguish `Certificate`, `LowerBound` and `ExactMinimum`. Both checked types retain the borrowed inputs.

## Search limits and counterexample

The [producer](../src/states/search.rs) tracks reachable states by exact length and total through 16 bytes. It refines future behavior by prepending bytes to previously selected tests or the empty word. If this cannot distinguish a class, immediate events agree and all successors remain equivalent under the selected tests. Induction then handles every continuation. Each split raises the number of classes. The search takes representatives from a largest observed group with equal length and total and attempts to shorten the resulting evidence. No shortest-certificate guarantee is needed. The receiver reruns the supplied words directly.

```sh
"$s" explain "$d/late.ft01" 1 < "$d/late.sl01"
```

```json
{"verified_lower_bound":1,"policy_upper_bound":10,"exact_minimum":null}
```

The true minimum here is two. After a zero first byte and k additional bytes the total is ⌊k/4⌋. After any other first byte it is 1 + ⌈k/5⌉. The two totals first coincide after 21 bytes at 5. One more byte gives 5 versus 6. A single bit for the branch suffices given position and count. The [Lean calculation](../proof/lean/Splendida/LateCut.lean) relates the complete literal ten-row table to those formulas and proves the delayed separation. The bound from limited search is strictly weaker. Raising the size limit whenever a counterexample appears would obscure this distinction.

## Independent replay

Run `python3 -IBSO tests/state_replay.py target/release/splendida-states`. Add `--kernel` with the [optional Lean toolchain](../proof/lean/README.md) installed. The [second decoder](../proof/lean/Splendida/StateEvidence.lean) and [kernel replay](../proof/lean/StateReplay.lean) use a narrower envelope of at most 16 policy states, 1,024 table bytes and 518 evidence bytes. A successful literal theorem application gives an injection into every admissible control type and correctness of the policy machine. The reply is `SN01`, requested minimum as one byte, two little-endian 16-bit lengths for table and certificate, then those exact inputs in order. Check the status and entire reply with a trusted local toolchain. This transcript is not portable proof authority.

The [independent small-case tests](../tests/states.rs) compare bounded synthesis with word enumeration and reachable sets on all 256 labeled two-state binary-input machines with one event bit per transition and 288 larger sampled machines. Tests also cover the maximum packet, a delayed minimum, and receiver changes. Neither empirical agreement nor the literal Lean route establishes a formal refinement of the Rust implementation.
