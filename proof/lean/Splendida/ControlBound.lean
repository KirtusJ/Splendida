import Splendida.Representation

/-! Lower bounds for exact reports when the visible offset and tally can
    influence the next transition. No claim about arbitrary hidden storage. -/
namespace Splendida.ControlBound
open Representation Traverse

/-- All persistent information consists of control, a tally and the byte
    offset. At fixed offset and control, the report identifies the tally. -/
structure Device (Q T : Type) where
  initial : Q × T
  step : Nat → Q × T → UInt8 → Q × T
  output : Nat → Q → T → Nat
  unique : ∀ n q t u, output n q t = output n q u → t = u

namespace Device
variable {Q T : Type}

def run (d : Device Q T) (k : Nat) (p : Q × T) : Bytes → Q × T
  | [] => p
  | b::xs => run d (k+1) (d.step k p b) xs

def after (d : Device Q T) (w : Bytes) := d.run 0 d.initial w

def report (d : Device Q T) (w : Bytes) :=
  d.output w.length (d.after w).1 (d.after w).2

theorem append (d : Device Q T) (w z : Bytes) (k : Nat) (p : Q × T) :
    d.run k p (w++z) = d.run (k+w.length) (d.run k p w) z := by
  induction w generalizing k p with
  | nil => simp [run]
  | cons b w ih =>
    simp only [List.cons_append, run, List.length_cons, ih]
    rw [show k+1+w.length = k+(w.length+1) by omega]

theorem continue_eq (d : Device Q T) (u v : Bytes)
    (len : u.length = v.length) (rep : d.report u = d.report v)
    (same : (d.after u).1 = (d.after v).1) (z : Bytes) :
    d.report (u++z) = d.report (v++z) := by
  unfold report at rep
  rw [len, same] at rep
  have full : d.after u = d.after v :=
    Prod.ext same (d.unique _ _ _ _ rep)
  have next : d.after (u++z) = d.after (v++z) := by
    unfold after at *
    rw [append, append, len, full]
  simp only [report, next, List.length_append, len]

end Device

def count (t : Spec) (w : Bytes) := (Fold.run t.rule 0 w).2

/-- The abstract policy itself can use its states and a literal count. -/
def machine (t : Spec) : Device (State t) Nat where
  initial := (0,0)
  step := fun _ p b =>
    let v := t.rule p.1 b
    (v.1, p.2 + Fold.weight v.2)
  output := fun _ _ n => n
  unique := fun _ _ _ _ h => h

theorem machine_run (t : Spec) (x : State t) (n k : Nat) (w : Bytes) :
    (machine t).run k (x,n) w =
      ((Fold.run t.rule x w).1, n + (Fold.run t.rule x w).2) := by
  induction w generalizing x n k with
  | nil => simp [Device.run, Fold.run]
  | cons b w ih =>
    simp only [Device.run, Fold.run]
    change (machine t).run (k+1) ((t.rule x b).1, n + Fold.weight (t.rule x b).2) w = _
    rw [ih]
    simp only [Nat.add_assoc]

theorem upper (t : Spec) (w : Bytes) : (machine t).report w = count t w := by
  change ((machine t).run 0 (0,0) w).2 = _
  rw [machine_run]
  simp [count]

structure Witness where
  n : Nat
  prefixAt : Fin n → Bytes
  tests : List Bytes

def agrees (t : Spec) (w : Witness) {Q T : Type} (d : Device Q T) : Prop :=
  ∀ i, d.report (w.prefixAt i) = count t (w.prefixAt i) ∧
    ∀ z ∈ w.tests, d.report (w.prefixAt i ++ z) = count t (w.prefixAt i ++ z)

def profile (t : Spec) (w : Witness) (i : Fin w.n) : List Nat :=
  w.tests.map fun z => count t (w.prefixAt i ++ z)

def apart (t : Spec) (w : Witness) : Bool :=
  every w.n (fun i => every w.n (fun j =>
    decide ((w.prefixAt i).length = (w.prefixAt j).length ∧
      count t (w.prefixAt i) = count t (w.prefixAt j) ∧
      (profile t w i = profile t w j → i = j))))

theorem lower (t : Spec) (w : Witness) (ok : apart t w = true)
    {Q T : Type} (d : Device Q T) (h : agrees t w d) :
    ∃ embed : Fin w.n → Q, ∀ i j, embed i = embed j → i = j := by
  simp only [apart, every_iff, decide_eq_true_eq] at ok
  refine ⟨fun i => (d.after (w.prefixAt i)).1, ?_⟩
  intro i j same
  obtain ⟨len,events,sep⟩ := ok i j
  have equal := (h i).1.trans (events.trans (h j).1.symm)
  apply sep
  unfold profile
  apply List.map_congr_left
  intro z hz
  exact ((h i).2 z hz).symm.trans
    ((d.continue_eq _ _ len equal same z).trans ((h j).2 z hz))

#print axioms lower
#print axioms upper
end Splendida.ControlBound
