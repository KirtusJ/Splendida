import Splendida.Cascade
import Splendida.RegisterProof

/-! A common table identity joins the two claims. From ANY initial pair,
    a represented call returns the exact cascade count and the compressed
    pair state. No unique inverse from the pair representation is implied. -/
namespace Splendida.CascadeBridge
open Traverse Representation Cascade CheckedRun

def check (abi : Abi) (a b d target quotient image codeMap : Bytes) : Bool :=
  Cascade.check a b d target quotient &&
  RegisterProof.check abi image target codeMap

def Claim (abi : Abi) (a b d target quotient image codeMap : Bytes) : Prop :=
  ∃ (c : Circuit) (t : Spec) (f : Pair c → State t) (p : List RegisterRule.Rule)
      (e : State t → UInt8),
    readInputs a b d = some c ∧ readTable target = some t ∧
    readMap c t quotient = some f ∧ f (0,0) = 0 ∧
    (∀ k, ∃ s, f s = k) ∧ Fold.Agrees (step c) t.rule f ∧
    RegisterImage.decode abi image = some p ∧
    mapFor abi t.last codeMap = some e ∧ RegisterRule.typed p = true ∧
    e 0 = 0 ∧ (∀ x y, e x = e y → x = y) ∧
    ∀ (mem : Nat → UInt8) (base len : Nat) (s : Pair c),
      let n := len % Cursor.W32
      let out := Fold.run (step c) s (Cursor.slice mem base 0 n)
      base + n ≤ Cursor.W64 →
      ∃ z, Countdown.run (RegisterRule.step p) mem base len (e (f s)) = some z ∧
        z.ptr = (base + n) % Cursor.W64 ∧ z.left = 0 ∧ z.count ≤ n ∧
        z.trace = (List.range n).map (fun j => base+j) ∧
        z.st = e (f out.1) ∧ z.count = out.2 ∧
        packed z.st z.count % 4294967296 = out.2 ∧
        packed z.st z.count / 4294967296 % 256 = (e (f out.1)).toNat ∧
        packed z.st z.count < 1099511627776

theorem join (abi : Abi) (a b d target quotient image codeMap : Bytes)
    (fc : Cascade.Claim a b d target quotient)
    (reg : RegisterProof.Claim abi image target codeMap) :
    Claim abi a b d target quotient image codeMap := by
  obtain ⟨c,t,f,read,pivot,m,zero,onto,agree,steps⟩ := fc
  obtain ⟨p,u,e,decode,pivot',evidence,ty,reset,inj,_,sim⟩ := reg
  have same := Option.some.inj (pivot.symm.trans pivot')
  subst u
  refine ⟨c,t,f,p,e,read,pivot,m,zero,onto,agree,decode,evidence,ty,reset,inj,?_⟩
  intro mem base len s n out fit
  have h := sim mem base len (f s) fit
  rw [steps] at h
  exact h

theorem sound (abi : Abi) (a b d target quotient image codeMap : Bytes)
    (ok : check abi a b d target quotient image codeMap = true) :
    Claim abi a b d target quotient image codeMap := by
  have ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  exact join abi a b d target quotient image codeMap
    (Cascade.sound a b d target quotient l)
    (RegisterProof.sound abi image target codeMap r)

#print axioms join
#print axioms sound
end Splendida.CascadeBridge
