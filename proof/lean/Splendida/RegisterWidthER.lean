import Splendida.RegisterWidthOps
import Splendida.RegisterProof

/-! Recover the literals for ER01 from the same image and rule boundaries
    as RegisterImage. The width model neither supplies a replacement policy
    nor accepts an image on the strength of an unchecked annotation. -/
namespace Splendida.RegisterWidth.ER
open Traverse RegisterRule

/-- Used only after RegisterImage.window succeeds. Step over each checked
    fixed fragment and retain the values for execution at machine widths. -/
private def windowFields (src : Bytes) : Option Op := do
  let base :: _ :: _ :: _ :: xs := src.drop 5 | none
  let lo :: hi :: _ :: _ :: ys := xs.drop 2 | none
  let data := ys.drop 6
  let shift :: tail := (data.drop 4).drop 2 | none
  let cc :: _ := tail.drop 18 | none
  return .window base.toNat (RegisterImage.little [lo,hi]) shift.toNat
    (RegisterImage.little (data.take 4)) (cc == 0x93)

private def annotate (src : Bytes) : Rule → Option Op
  | .base i => some (.base i)
  | .extra (.byte .temp _) => do
    let (rows, _) ← RegisterImage.moreBanks 8 0 (src.drop 6)
    return .bank rows
  | .extra (.byte .state _) => some (.replaceState (RegisterImage.little ((src.drop 8).take 4)))
  | .extra (.bit .input _) => windowFields src
  | _ => none

private theorem skipped {fixed src rest : Bytes}
    (ok : RegisterImage.takeExact fixed src = some rest) :
    src.drop fixed.length = rest := by
  simp only [RegisterImage.takeExact, bind, Option.bind_eq_some,
    Option.pure_def, Option.some.injEq] at ok
  obtain ⟨_,_,h⟩ := ok
  exact h

private theorem guarded {p : Prop} [Decidable p] {u : Unit}
    (ok : guard p = some u) : p := by
  by_cases h : p
  · exact h
  · simp [guard,h] at ok

private def Annotates (src : Bytes) (r : Rule) : Prop :=
  ∃ op, annotate src r = some op ∧ op.erase = r ∧ op.Valid

private theorem bank_fields {src rest : Bytes} {r : Rule}
    (ok : RegisterImage.bank src = some (r,rest)) : Annotates src r := by
  simp only [RegisterImage.bank, bind, Option.bind_eq_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨xs,pre,⟨rows,tail⟩,banks,_,_,_,_,rfl,_⟩ := ok
  refine ⟨.bank rows, ?_, rfl, trivial⟩
  have off : src.drop 6 = xs := skipped pre
  simp [annotate, off, banks]

private theorem state_fields {src rest : Bytes} {r : Rule}
    (ok : RegisterImage.replaceState src = some (r,rest)) : Annotates src r := by
  simp only [RegisterImage.replaceState, bind, Option.bind_eq_some, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨xs,pre,_,_,rfl,_⟩ := ok
  refine ⟨.replaceState (RegisterImage.little (xs.take 4)), ?_, rfl, trivial⟩
  have off : src.drop 8 = xs := skipped pre
  simp [annotate, off]

private theorem window_fields {src rest : Bytes} {r : Rule}
    (ok : RegisterImage.window src = some (r,rest)) : Annotates src r := by
  simp only [RegisterImage.window, bind, Option.bind_eq_some, Option.pure_def] at ok
  obtain ⟨_,pre,ok⟩ := ok
  split at ok
  next base xs =>
    obtain ⟨_,cmp,ok⟩ := Option.bind_eq_some.mp ok
    split at ok
    next lo hi ys =>
      simp only [Option.bind_eq_some] at ok
      obtain ⟨data,mask,_,div,ok⟩ := ok
      split at ok
      next shift tail =>
        simp only [Option.bind_eq_some] at ok
        obtain ⟨_,d,_,bounds,_,skip,ok⟩ := ok
        split at ok
        next cc more =>
          simp only [Option.bind_eq_some, Option.some.injEq, Prod.mk.injEq] at ok
          obtain ⟨_,_,_,_,rfl,_⟩ := ok
          refine ⟨.window base.toNat (RegisterImage.little [lo,hi]) shift.toNat
            (RegisterImage.little (data.take 4)) (cc == 0x93), ?_, rfl,
            guarded d, guarded bounds⟩
          have i : src.drop 5 = base :: 0 :: 0 :: 0 :: xs := skipped pre
          have j : xs.drop 2 = lo :: hi :: 0 :: 0 :: ys := skipped cmp
          have k : ys.drop 6 = data := skipped mask
          have l : (data.drop 4).drop 2 = shift :: tail := skipped div
          have m : tail.drop 18 = cc :: more := skipped skip
          simp [annotate, windowFields, i,j,k,l,m]
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

private theorem one {src rest : Bytes} {r : Rule}
    (ok : RegisterImage.readOne src = some (r,rest)) : Annotates src r := by
  unfold RegisterImage.readOne at ok
  split at ok
  · exact bank_fields ok
  · exact window_fields ok
  · exact state_fields ok
  · cases h : Traverse.first src with
    | none => simp [h] at ok
    | some pair =>
      rw [h] at ok
      change some (.base pair.1, pair.2) = some (r,rest) at ok
      cases ok
      exact ⟨.base pair.1,rfl,rfl,trivial⟩

/-- Reuse the original boundary at every step. The fuel is exactly the
    rule count bound of RegisterImage.read. -/
private def read : Nat → Bytes → Option (List Op)
  | _, [] => some []
  | 0, _ :: _ => none
  | k+1, b :: bs => do
    let (r,tail) ← RegisterImage.readOne (b::bs)
    let op ← annotate (b::bs) r
    return op :: (← read k tail)

private theorem read_ok {src : Bytes} {p : List Rule} {fuel : Nat}
    (ok : RegisterImage.read fuel src = some p) :
    ∃ q, read fuel src = some q ∧ q.map Op.erase = p ∧ ∀ op ∈ q, op.Valid := by
  induction fuel generalizing src p with
  | zero =>
    cases src with
    | nil => cases ok; exact ⟨[],rfl,rfl,by simp⟩
    | cons => contradiction
  | succ k ih =>
    cases src with
    | nil => cases ok; exact ⟨[],rfl,rfl,by simp⟩
    | cons b bs =>
      simp only [RegisterImage.read, bind, Option.bind_eq_some, Option.pure_def,
        Option.some.injEq] at ok
      obtain ⟨⟨r,tail⟩,front,rs,more,rfl⟩ := ok
      obtain ⟨op,ann,back,good⟩ := one front
      obtain ⟨ops,done,erase,valid⟩ := ih more
      exact ⟨op::ops, by simp [read,front,ann,done],
        by simp [back,erase], List.forall_mem_cons.mpr ⟨good,valid⟩⟩

private def bodyBytes (a : Abi) (image : Bytes) : Bytes :=
  let n := image.length - ((RegisterImage.prefixBytes a).length + 33)
  (image.drop ((RegisterImage.prefixBytes a).length + 14)).take n

/-- First require acceptance by the existing decoder, including its full
    envelope, rule grammar and typing checks. -/
def decode (a : Abi) (image : Bytes) : Option (List Op) := do
  let _ ← RegisterImage.decode a image
  read 64 (bodyBytes a image)

theorem annotates {a : Abi} {image : Bytes} {p : List Rule}
    (ok : RegisterImage.decode a image = some p) :
    ∃ q, decode a image = some q ∧ q.map Op.erase = p ∧ ∀ op ∈ q, op.Valid := by
  have parsed : RegisterImage.parse a image = some p := by
    unfold RegisterImage.decode at ok
    split at ok
    · contradiction
    next h =>
      split at ok
      · cases ok; exact h
      · contradiction
  simp only [RegisterImage.parse, bind, Option.bind_eq_some] at parsed
  obtain ⟨_,_,_,_,readBody⟩ := parsed
  obtain ⟨q,found,erase,good⟩ := read_ok readBody
  exact ⟨q, by simp [decode,ok,bodyBytes,found], erase, good⟩

theorem accepted {a : Abi} {image : Bytes} {p : List Rule}
    (ok : RegisterImage.decode a image = some p) :
    ∃ q, decode a image = some q ∧ q.map Op.erase = p ∧
      IsStep (execute q) (RegisterRule.step p) := by
  obtain ⟨q,found,eq,good⟩ := annotates ok
  subst p
  exact ⟨q,found,rfl,simulates good (RegisterImage.typed ok)⟩

theorem decode_sound {a : Abi} {image : Bytes} {q : List Op}
    (ok : decode a image = some q) :
    RegisterImage.decode a image = some (q.map Op.erase) ∧
    (∀ op ∈ q, op.Valid) ∧ IsStep (execute q) (RegisterRule.step (q.map Op.erase)) := by
  obtain ⟨p,original,_⟩ := Option.bind_eq_some.mp ok
  obtain ⟨ops,found,erase,good⟩ := annotates original
  have eq := Option.some.inj (found.symm.trans ok)
  subst ops p
  exact ⟨original,good,simulates good (RegisterImage.typed original)⟩

private theorem type_prefix (pre post : List Rule) (t u : Register.Typing)
    (h : typeOf t (pre ++ post) = some u) : ∃ y, typeOf t pre = some y := by
  induction pre generalizing t with
  | nil => exact ⟨t,rfl⟩
  | cons op pre ih =>
    obtain ⟨a,one,rest⟩ := Option.bind_eq_some.mp h
    obtain ⟨y,done⟩ := ih a rest
    exact ⟨y,by simp [typeOf,one,done]⟩

/-- No assertion about the intermediate register values inside a bank,
    a window or a state substitution is needed at this boundary. -/
theorem boundary {a : Abi} {image : Bytes} {pre post : List Op}
    (ok : decode a image = some (pre ++ post)) :
    ∃ t, typeOf Register.start (pre.map Op.erase) = some t ∧ Clean (execute pre) t := by
  obtain ⟨original,good,_⟩ := decode_sound ok
  have valid := RegisterImage.typed original
  cases full : typeOf Register.start ((pre ++ post).map Op.erase) with
  | none => simp only [typed,full] at valid; contradiction
  | some u =>
    rw [List.map_append] at full
    obtain ⟨ty,ready⟩ := type_prefix _ _ Register.start u full
    have prefixGood : ∀ op ∈ pre, op.Valid := fun op h => good op (by simp [h])
    exact ⟨ty,ready,fun n s x scratch =>
      high_zero (progress (entry_refines n s x scratch) pre prefixGood ready)⟩

open Representation

theorem checked {a : Abi} {image table cert : Bytes}
    (ok : RegisterProof.check a image table cert = true) :
    ∃ (q : List Op) (t : Spec) (e : State t → UInt8),
      decode a image = some q ∧ RegisterImage.decode a image = some (q.map Op.erase) ∧
      readTable table = some t ∧ mapFor a t.last cert = some e ∧ Implements (execute q) t e := by
  unfold RegisterProof.check at ok
  split at ok
  next p t img tbl =>
    split at ok
    next e rep =>
      obtain ⟨q,found,erase,correct⟩ := accepted img
      obtain ⟨_,_,ag⟩ := agreement t e (RegisterRule.step p) ok
      exact ⟨q,t,e,found,by rw [erase]; exact img,tbl,rep,
        implements_of_agreement correct (Fold.run_encode _ _ _ ag)⟩
    next => contradiction
  next => contradiction

#print axioms annotates
#print axioms accepted
#print axioms decode_sound
#print axioms boundary
#print axioms checked
end Splendida.RegisterWidth.ER
