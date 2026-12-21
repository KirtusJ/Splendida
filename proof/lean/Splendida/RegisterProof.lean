import Splendida.RegisterImage
import Splendida.Countdown
import Splendida.CheckedRun

/-! ER01 agreement and traversal in the decoded model. The byte-pattern
    meanings, calling convention and readable immutable buffer are premises.
    No theorem equates the Rust checker to this definition. -/
namespace Splendida.RegisterProof
open Representation Traverse CheckedRun

def check (abi : Abi) (image table cert : Bytes) : Bool :=
  match RegisterImage.decode abi image, readTable table with
  | some p, some t =>
    match mapFor abi t.last cert with
    | some e => conforms t e (RegisterRule.step p)
    | none => false
  | _, _ => false

def Claim (a : Abi) (image table cert : Bytes) : Prop :=
  ∃ (p : List RegisterRule.Rule) (t : Spec) (e : State t → UInt8),
    RegisterImage.decode a image = some p ∧ readTable table = some t ∧
    mapFor a t.last cert = some e ∧ RegisterRule.typed p = true ∧
    e 0 = 0 ∧ (∀ x y, e x = e y → x = y) ∧
    (∀ (s x j : UInt8),
      let v := RegisterRule.run (Register.enter s x j) p
      v.adds = 1 ∧ v.count ≤ 1 ∧
      (v.lanes .state, v.count) =
        ((RegisterRule.step p s x).1, Fold.weight (RegisterRule.step p s x).2)) ∧
    ∀ (mem : Nat → UInt8) (base len : Nat) (s : State t),
      let n := len % Cursor.W32
      let out := Fold.run t.rule s (Cursor.slice mem base 0 n)
      base + n ≤ Cursor.W64 →
      ∃ d, Countdown.run (RegisterRule.step p) mem base len (e s) = some d ∧
        d.ptr = (base + n) % Cursor.W64 ∧ d.left = 0 ∧ d.count ≤ n ∧
        d.trace = (List.range n).map (fun j => base+j) ∧
        d.st = e out.1 ∧ d.count = out.2 ∧
        packed d.st d.count % 4294967296 = out.2 ∧
        packed d.st d.count / 4294967296 % 256 = (e out.1).toNat ∧
        packed d.st d.count < 1099511627776

theorem sound (a : Abi) (image table cert : Bytes)
    (ok : check a image table cert = true) :
    Claim a image table cert := by
  unfold check at ok
  split at ok
  next p t img tbl =>
    split at ok
    next e rep =>
      have ty := RegisterImage.typed img
      obtain ⟨z,inj,agree⟩ := agreement t e (RegisterRule.step p) ok
      refine ⟨p,t,e,img,tbl,rep,ty,z,inj,RegisterRule.sound ty,?_⟩
      intro mem base len s n out fit
      obtain ⟨d,ran,ptr,left,bnd,tr,ag⟩ :=
        Countdown.run_value (RegisterRule.step p) mem base len (e s) fit
      rw [Fold.run_encode _ _ _ agree] at ag
      have st : d.st = e out.1 := congrArg Prod.fst ag
      have ct : d.count = out.2 := congrArg Prod.snd ag
      have h : d.count < Cursor.W32 :=
        Nat.lt_of_le_of_lt bnd (Nat.mod_lt len (by decide))
      have ⟨low,high,cap⟩ := Cursor.pack_facts d.st.toNat d.count (UInt8.toNat_lt _) h
      exact ⟨d,ran,ptr,left,bnd,tr,st,ct,low.trans ct,high.trans (congrArg UInt8.toNat st),cap⟩
    next => contradiction
  next => contradiction

#print axioms sound
end Splendida.RegisterProof
