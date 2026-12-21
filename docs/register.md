# Register constants in streaming proofs

The receiver can select [ER01](https://github.com/KirtusJ/Emperor/blob/3ddf44842cf40ab628ddf69b594f6fb3ea3fd526/languages/x86-64/fold/REGISTER.md) for functions that hold packed constants in registers while scanning an immutable byte slice. ER01 changes the instruction rules, traversal, code length and the trust you place in those rules. It reuses the [FT01 policy, SF01 state map and search](fold.md). A receiver must **choose a profile before checking** and keep the exact inputs with the checked claim. Never choose the profile by accepting whichever verifier succeeds.

## Run locally

Use the [scalar counter](https://github.com/KirtusJ/Emperor/blob/3ddf44842cf40ab628ddf69b594f6fb3ea3fd526/languages/x86-64/fold/applications/utf8/README.md) from Emperor at `3ddf44842cf4`. Run in a POSIX shell from the Splendida root with the repositories side by side. Rust and Cargo suffice for the first three commands. The output is an untrusted proposed encoding of states. Verify it against the exact intended policy and bytes. No program under examination is executed.

```sh
cargo build --locked --offline --release
d=../Emperor/languages/x86-64/fold/applications/utf8
target/release/splendida-fold prove er01 sysv "$d/scalars.ft01" "$d/sysv.bin" > map.sf01 &&
  target/release/splendida-fold check er01 sysv "$d/scalars.ft01" "$d/sysv.bin" < map.sf01
```

Choose `windows` with `windows.bin` for the other calling convention. Verification succeeds silently with status 0, or reports a disagreement (1), rejected format (2) or usage/I/O issue (3). Treat all nonzero outcomes as failures. The library entry points are [`prove_profile` and `check_profile`](../src/fold/mod.rs). The returned checked view carries its profile, ABI, exact image, table and representation. A [stream](stream.md) callback must match the profile and ABI as well as the bytes. Existing `check` and `prove` calls and an omitted profile keep the EF01 domain. The count-only CLI does not handle ER01.

## What changes

The [standalone reader](../src/fold/native/er.rs) accepts one fixed countdown frame per calling convention and at most 64 body rules, 6–192 body bytes subject to the static obligations. It requires exact instruction boundaries, both branch distances, one typed event and the full return. Maximum image length is 234. The original EF01 limit remains 154. Packed operations define a temporary byte, classify the input as a bit, or substitute the low nibble selected by the state. Byte subtraction and CPU shift masking are checked independently of Emperor's code.

The [standalone fixture](../tests/register.rs) exercises the seven window scales and both polarities using a rotating state and a byte toggle. A wrong interpretation of the ABI tag fails map validation before inspection of the program. A map retagged to match the new ABI still cannot make the old instructions pass the envelope. A different predicate with valid types returns a concrete step disagreement. Run `cargo test --offline --locked --test register`.

## Optional kernel confirmation

```sh
cd proof/lean
lake build Splendida.RegisterProof Splendida.Observation
d=../../../Emperor/languages/x86-64/fold/applications/utf8
lake env lean -s 64000 --run FoldReplay.lean er01 sysv "$d/scalars.ft01" "$d/sysv.bin" < ../../map.sf01 > receipt.sv01
```

The inputs remain untrusted data. [FoldReplay](../proof/lean/FoldReplay.lean) first screens the inputs. Its positive path requires the kernel to accept a theorem about the literal image, table, witness and ABI in its imported environment. The output consists of `SV01`, the ABI byte (1 or 2), one image length byte, a little-endian u16 policy length and one witness length byte, followed by those three byte arrays in order. The consumer must check successful exit, exact framing, all bytes and EOF. The echo alone gives no assurance if its producer is untrusted. Re-run locally. The replay driver caps the policy at 1024 bytes and 16 states, and the witness at 22 bytes. The independent Rust checker accepts up to 256 states.

| Lean module | Responsibility |
| --- | --- |
| [RegisterRule](../proof/lean/Splendida/RegisterRule.lean) | Preserve initialized byte and bit facts through compound operations. Show one bounded event independent of the initial temporary. |
| [RegisterImage](../proof/lean/Splendida/RegisterImage.lean) | Recognize the literal envelope and operations, assigning the decoded model. |
| [Countdown](../proof/lean/Splendida/Countdown.lean) | Relate a decrementing length and wrapping pointer to the indexed cursor. Include zero length and wrap after the last read. |
| [RegisterProof](../proof/lean/Splendida/RegisterProof.lean) | Combine typing, all transition obligations and traversal into the claim on the supplied inputs. |

On acceptance, any represented starting state and input range fitting the address space give the specified state, bounded count, packed word and in-order read trace in the model. The domain uses the low 32 length bits. The [indexed-loop account](../proof/lean/Streaming.md) explains the underlying state and count argument. The countdown proof does not extend EF01-specific switching lemmas to distinct machine frames. Cross-frame reasoning needs an agreement for each frame.

The kernel result relies on Lean's standard axioms (propositional extensionality, classical choice and quotient soundness). It includes no full x86 instruction semantics, proof that the Rust executable refines Lean, production loader or authorization claim. The receiver still owns the problem specification, the original file identity, caller obligations and safe invocation. The proof covers all table rows even if some are unreachable. Search from zero may refuse unreachable rows.
