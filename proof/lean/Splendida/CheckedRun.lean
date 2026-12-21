import Splendida.Representation
import Splendida.Cursor

/-! One checked claim indexed by the ABI, image, receiver policy and witness.
    The instruction rules, ABI, transparent execution and valid input
    memory remain assumptions. This is not a theorem about a Rust binary. -/
namespace Splendida.CheckedRun

open Representation Traverse

def packed (s : UInt8) (n : Nat) := (s.toNat * 4294967296 + n) % 18446744073709551616

def Claim (a : Abi) (image table cert : Bytes) : Prop :=
  ∃ (p : List Register.Instruction) (t : Spec) (e : State t → UInt8),
    decode a image = some p ∧ readTable table = some t ∧
    mapFor a t.last cert = some e ∧ Register.typed p = true ∧
    e 0 = 0 ∧ (∀ x y, e x = e y → x = y) ∧
    (∀ (s x j : UInt8),
      let v := Register.eval (Register.enter s x j) p
      v.adds = 1 ∧ v.count ≤ 1 ∧
      (v.lanes .state, v.count) =
        ((Register.step p s x).1, Fold.weight (Register.step p s x).2)) ∧
    ∀ (mem : Nat → UInt8) (base len : Nat) (s : State t),
      let n := len % Cursor.W32
      let out := Fold.run t.rule s (Cursor.slice mem base 0 n)
      base + n ≤ Cursor.W64 →
      ∃ d, Cursor.run (Register.step p) mem base len (e s) = some d ∧
        d.i = n ∧ d.count ≤ n ∧
        d.trace = (List.range n).map (fun j => base+j) ∧
        d.st = e out.1 ∧ d.count = out.2 ∧
        packed d.st d.count % 4294967296 = out.2 ∧
        packed d.st d.count / 4294967296 % 256 = (e out.1).toNat ∧
        packed d.st d.count < 1099511627776

theorem sound (a : Abi) (image table cert : Bytes)
    (ok : Representation.check a image table cert = true) :
    Claim a image table cert := by
  obtain ⟨p,t,e,img,tbl,rep,ty,z,inj,eq⟩ := Representation.sound a image table cert ok
  refine ⟨p,t,e,img,tbl,rep,ty,z,inj,Traverse.accept img,?_⟩
  intro mem base len s n out fit
  obtain ⟨d,ran,idx,bnd,tr,ag⟩ := Cursor.run_value (Register.step p) mem base len (e s) fit
  rw [eq s] at ag
  have st : d.st = e out.1 := congrArg Prod.fst ag
  have ct : d.count = out.2 := congrArg Prod.snd ag
  have h : d.count < Cursor.W32 :=
    Nat.lt_of_le_of_lt bnd (Nat.mod_lt len (by decide))
  have ⟨low,high,cap⟩ := Cursor.pack_facts d.st.toNat d.count (UInt8.toNat_lt _) h
  exact ⟨d,ran,idx,bnd,tr,st,ct,low.trans ct,high.trans (congrArg UInt8.toNat st),cap⟩

#print axioms sound
end Splendida.CheckedRun
