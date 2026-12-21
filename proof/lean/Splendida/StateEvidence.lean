import Splendida.ControlBound

/-! SL01 checker for a receiver-selected FT01 table and minimum. -/
namespace Splendida.StateEvidence
open Traverse Representation ControlBound

def histories (width : Nat) :
    (n : Nat) → Bytes → Option ((Fin n → Bytes) × Bytes)
  | 0, bs => some (fun j => Fin.elim0 j,bs)
  | n+1, bs => do
    guard (width ≤ bs.length)
    let (more,rest) ← histories width n (bs.drop width)
    return (fun i => Fin.cases (motive := fun _ => Bytes) (bs.take width) more i,rest)

def words : Nat → Bytes → Option (List Bytes)
  | 0, [] => some []
  | n+1, k::bs => do
    guard (1 ≤ k.toNat ∧ k.toNat ≤ 16 ∧ k.toNat ≤ bs.length)
    return bs.take k.toNat :: (← words n (bs.drop k.toNat))
  | _, _ => none

def read : Bytes → Option Witness
  | 0x53::0x4c::0x30::0x31::n::width::k::data => do
    guard (1 ≤ n.toNat ∧ n.toNat ≤ 16 ∧ width.toNat ≤ 16 ∧ k.toNat < n.toNat)
    let (p,tail) ← histories width.toNat n.toNat data
    return ⟨n.toNat,p,← words k.toNat tail⟩
  | _ => none

def check (goal : Nat) (table cert : Bytes) : Bool :=
  match readTable table, read cert with
  | some t, some w =>
    decide (1 ≤ goal ∧ goal ≤ w.n ∧ w.n ≤ t.last.toNat + 1) && apart t w
  | _, _ => false

/-- At least the requested number of different control states, even for
    devices correct only on the finite witness and its named suffixes. -/
def Claim (goal : Nat) (table cert : Bytes) : Prop :=
  ∃ t w, readTable table = some t ∧ read cert = some w ∧
    1 ≤ goal ∧ goal ≤ w.n ∧ w.n ≤ t.last.toNat + 1 ∧
    (∀ xs, (machine t).report xs = count t xs) ∧
    ∀ (Q T : Type) (d : Device Q T), agrees t w d →
      ∃ f : Fin w.n → Q, ∀ i j, f i = f j → i = j

theorem sound (goal : Nat) (table cert : Bytes)
    (ok : check goal table cert = true) : Claim goal table cert := by
  unfold check at ok
  split at ok
  next t w h₁ h₂ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨one,enough,fits⟩,e⟩ := ok
    exact ⟨t,w,h₁,h₂,one,enough,fits,upper t,fun _ _ d h => lower t w e d h⟩
  next => contradiction

#print axioms sound
end Splendida.StateEvidence
