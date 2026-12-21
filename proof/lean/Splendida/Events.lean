import Splendida.Select

/-! Compare two different ways to update the same cumulative report.
The reader combines counts and a local position. An independent receiver
visits every byte in order. Both carry state from the end of the prefix. -/
namespace Splendida.Events
open Select
variable {S : Type}

structure Observation (S : Type) where
  length : Nat
  count : Nat
  state : S
  offset : Option Nat
  deriving DecidableEq

def report (f : Fold.Step S) (s : S) (k : Nat) (xs : List UInt8) : Observation S :=
  ⟨xs.length, (Fold.run f s xs).2, (Fold.run f s xs).1, (offsets f s xs)[k]?⟩

def join (f : Fold.Step S) (k : Nat) (v : Observation S) (ys : List UInt8) :
    Observation S :=
  let r := Fold.run f v.state ys
  let found := if k < v.count then v.offset else
    (offsets f v.state ys)[k - v.count]?.map (fun j => v.length + j)
  ⟨v.length + ys.length, v.count + r.2, r.1, found⟩

theorem join_correct (f : Fold.Step S) (s : S) (k : Nat) (xs ys : List UInt8) :
    join f k (report f s k xs) ys = report f s k (xs ++ ys) := by
  simp only [join, report, Fold.run_append, split_offsets, List.length_append]
  by_cases h : k < (Fold.run f s xs).2
  · have lt : k < (offsets f s xs).length := by rwa [size]
    rw [if_pos h, List.getElem?_append_left lt]
  · have ge : (offsets f s xs).length ≤ k := by rw [size]; omega
    rw [if_neg h, List.getElem?_append_right ge, size, List.getElem?_map]

def advance (f : Fold.Step S) (k : Nat) (v : Observation S) (x : UInt8) :
    Observation S :=
  let r := f v.state x
  let found := if r.2 = true ∧ v.count = k then some v.length else v.offset
  ⟨v.length + 1, v.count + Fold.weight r.2, r.1, found⟩

private theorem lastByte (f : Fold.Step S) (s : S) (k : Nat) (xs : List UInt8) (x : UInt8) :
    advance f k (report f s k xs) x = report f s k (xs ++ [x]) := by
  rw [← join_correct]
  by_cases h : k < (Fold.run f s xs).2
  · have ne : (Fold.run f s xs).2 ≠ k := by omega
    simp [advance, join, report, h, ne, Fold.run]
  have miss := (absent f s xs k).mpr (by omega)
  by_cases eq : (Fold.run f s xs).2 = k
  · cases hx : (f (Fold.run f s xs).1 x).2 <;>
      simp [advance, join, report, h, eq, miss, Fold.run, offsets, hx]
  · have lt : 0 < k - (Fold.run f s xs).2 := by omega
    have empty : (offsets f (Fold.run f s xs).1 [x])[k - (Fold.run f s xs).2]? = none :=
      (absent _ _ _ _).mpr (by
        have := Fold.count_le_length f (Fold.run f s xs).1 [x]
        simp only [List.length_cons, List.length_nil] at this
        omega)
    simp [advance, join, report, h, eq, miss, Fold.run, empty]

/-- The sequential replay need not use the same indexing algorithm. -/
theorem sequential (f : Fold.Step S) (s : S) (k : Nat) (xs ys : List UInt8) :
    ys.foldl (advance f k) (report f s k xs) = report f s k (xs ++ ys) := by
  induction ys generalizing xs with
  | nil => simp
  | cons b ys ih => rw [List.foldl_cons, lastByte, ih]; simp

/-- Reject before processing overlong prefixes. Equality
    checks all fields. A refusal returns the previous prefix unchanged. -/
def verify [DecidableEq S] (f : Fold.Step S) (k : Nat)
    (v : Observation S) (ys : List UInt8) (next : Observation S) :
    Bool × Observation S :=
  if v.length + ys.length < Cursor.W64 ∧ ys.foldl (advance f k) v = next then
    (true, next)
  else (false, v)

theorem verify_iff [DecidableEq S] (f : Fold.Step S) (s : S) (k : Nat)
    (xs ys : List UInt8) (next : Observation S) :
    verify f k (report f s k xs) ys next =
    if (xs ++ ys).length < Cursor.W64 ∧ join f k (report f s k xs) ys = next then
      (true, next) else (false, report f s k xs) := by
  rw [verify, sequential, join_correct, List.length_append]
  rfl

#print axioms join_correct
#print axioms sequential
#print axioms verify_iff
end Splendida.Events
