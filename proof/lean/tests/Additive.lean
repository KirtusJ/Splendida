import Splendida.Additive

/-! A method may fail the all-seeds test while remaining valid from one
specified seed. Characterize that distinction without changing admission. -/
namespace Splendida.Additive.Fixed
open Splendida.Fold

variable {n : Nat} (t : Step (Fin (n+1))) (w : UInt8 → Nat) (start : Fin (n+1))

def AtStart : Prop :=
  ∀ xs, value t start xs = start.val + (xs.map w).sum

def OnReached : Prop :=
  ∀ xs b, let s := (run t start xs).1
          cell t s b = s.val + w b

theorem oneMore (xs : List UInt8) (b : UInt8) :
    value t start (xs ++ [b]) =
    cell t (run t start xs).1 b + (n+1) * (run t start xs).2 := by
  simp [value, run_append, run, cell, Nat.mul_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

private theorem addLast (xs : List Nat) (x : Nat) :
    (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc]

theorem fixed_iff : AtStart t w start ↔ OnReached t w start := by
  constructor
  · intro h xs b
    have h₀ := h xs
    have h₁ := h (xs ++ [b])
    rw [oneMore] at h₁
    simp only [List.map_append, List.map_cons, List.map_nil, addLast] at h₁
    unfold value at h₀
    dsimp only
    omega
  · intro h xs
    have aux : ∀ ys ps, value t (run t start ps).1 ys =
        (run t start ps).1.val + (ys.map w).sum := by
      intro ys
      induction ys with
      | nil => intro ps; simp [value, run]
      | cons b ys ih =>
        intro ps
        have a := h ps b
        have j := ih (ps ++ [b])
        simp only [run_append, run] at j
        unfold value at j ⊢
        simp only [run, List.map_cons, List.sum_cons, Nat.mul_add]
        dsimp only at a
        unfold cell at a
        omega
    exact aux xs []

def reset : Step (Fin 2) := fun _ _ => (0,false)

example : AtStart reset (fun _ => 0) 0 := by
  rw [fixed_iff]
  intro xs b
  have h : (run reset 0 xs).1 = 0 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp [h, cell, reset, weight]

example : accepts reset ≠ true := by
  intro h
  have bad := (local_iff reset _).mpr ((accepts_iff reset).mp h) 1 0
  revert bad
  decide

end Splendida.Additive.Fixed
