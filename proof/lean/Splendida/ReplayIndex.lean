import Splendida.Representation

/-! Scoped replay of an FT01 policy through two tables of byte indices.
The candidate constructor is immaterial. Validation inspects every
transition. The previous event is discarded before each column lookup. -/
namespace Splendida.ReplayIndex
open Representation Fold Traverse

/-- Two total tables, each with exactly the domain of a single byte. -/
structure Layout where
  cls : UInt8 → UInt8
  cells : UInt8 → UInt8

def base (s : Nat) : UInt8 := UInt8.ofNat (16 * s)

def agrees (q : Nat) (z : UInt8) : Prop :=
  z &&& 240 = base q ∧ (z >>> 4).toNat = q

instance (q : Nat) (z : UInt8) : Decidable (agrees q z) := by
  unfold agrees
  infer_instance

def emit (z : UInt8) : Bool := z &&& 1 == 1

def step (l : Layout) : Step UInt8 := fun z b =>
  let next := l.cells ((z &&& 240) ||| l.cls b)
  (next, emit next)

def conforms (t : Spec) (l : Layout) : Bool :=
  let n := t.last.toNat + 1
  decide (n ≤ 16) &&
  every n fun s =>
    decide (agrees s.val (base s.val)) &&
    allBytes fun b =>
      let e := t.rule s b
      let z := l.cells (base s.val ||| l.cls b)
      decide ((l.cls b).toNat < 16 ∧ agrees e.1.val z ∧
        (z &&& 15).toNat = weight e.2 ∧ emit z = e.2)

theorem simulate (t : Spec) (l : Layout) (ok : conforms t l = true)
    (s : State t) (z : UInt8) (initial : agrees s.val z) (xs : Bytes) :
    agrees (run t.rule s xs).1.val (run (step l) z xs).1 ∧
    (run (step l) z xs).2 = (run t.rule s xs).2 := by
  simp only [conforms, Bool.and_eq_true, every_iff, bytes_iff, decide_eq_true_eq] at ok
  induction xs generalizing s z with
  | nil => exact ⟨initial, rfl⟩
  | cons b bs ih =>
    have one := (ok.2 s).2 b
    simp only [run, step, initial.1]
    have more := ih (t.rule s b).1 _ one.2.1
    refine ⟨more.1, ?_⟩
    rw [one.2.2.2, more.2]

def check (raw : Bytes) (l : Layout) : Bool :=
  match readTable raw with
  | none => false
  | some t => conforms t l

/-- Recovery of the high nibble and the full count at every chunk end. -/
def Claim (raw : Bytes) (l : Layout) : Prop :=
  ∃ t : Spec, readTable raw = some t ∧ t.last.toNat < 16 ∧
  (∀ b, (l.cls b).toNat < 16) ∧
  ∀ (s : State t) (xs : Bytes),
    let p := run (step l) (base s.val) xs
    (p.1 >>> 4).toNat = (run t.rule s xs).1.val ∧
    p.2 = (run t.rule s xs).2 ∧ p.2 ≤ xs.length

theorem sound (raw : Bytes) (l : Layout) (ok : check raw l = true) :
    Claim raw l := by
  unfold check at ok
  split at ok
  next => contradiction
  next t h =>
    have k := ok
    simp only [conforms, Bool.and_eq_true, every_iff, bytes_iff, decide_eq_true_eq] at k
    refine ⟨t, h, k.1, fun b => ((k.2 0).2 b).1, ?_⟩
    intro s xs
    have v := simulate t l ok s _ (k.2 s).1 xs
    exact ⟨v.1.2, v.2, count_le_length _ _ _⟩

#print axioms simulate
#print axioms sound
end Splendida.ReplayIndex
