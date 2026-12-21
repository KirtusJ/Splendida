import Splendida.Fold

namespace Splendida.Fold

variable {L R : Type} (left : Step L) (right : Step R)

/-- SD01 must report a difference on exactly the final byte of the
    supplied word. Other, shorter words are a separate question. -/
def firstDiff (l : L) (r : R) : List UInt8 → Bool
  | [] => false
  | b :: rest =>
    let p := left l b
    let q := right r b
    if rest.isEmpty then decide (p.2 ≠ q.2)
    else decide (p.2 = q.2) && firstDiff p.1 q.1 rest

def Distinguishes (l : L) (r : R) (xs : List UInt8) : Prop :=
  (run left l xs).2 ≠ (run right r xs).2 ∧
  ∀ n, n < xs.length →
    (run left l (xs.take n)).2 = (run right r (xs.take n)).2

theorem diff_sound (l : L) (r : R) (xs : List UInt8)
    (h : firstDiff left right l r xs = true) :
    Distinguishes left right l r xs := by
  induction xs generalizing l r with
  | nil => contradiction
  | cons b rest ih =>
    cases rest with
    | nil =>
      have neq : (left l b).2 ≠ (right r b).2 := by simpa [firstDiff] using h
      constructor
      · simp only [run, Nat.add_zero]
        cases hl : (left l b).2 <;> cases hr : (right r b).2 <;>
          simp_all [weight]
      · intro n hn
        have : n = 0 := by simpa using hn
        subst n
        rfl
    | cons c tail =>
      simp only [firstDiff, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨last, prior⟩ := ih _ _ h.2
      constructor
      · simp only [run, h.1] at last ⊢
        exact fun eq => last (Nat.add_left_cancel eq)
      · intro n hn
        cases n with
        | zero => rfl
        | succ n =>
          have small : n < (c :: tail).length := Nat.lt_of_succ_lt_succ hn
          simp only [List.take_succ_cons, run, h.1, prior n small]

#print axioms diff_sound
end Splendida.Fold
