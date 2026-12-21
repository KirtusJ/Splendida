import Splendida.Fold

namespace Splendida.Fold

def crlf : Step Bool :=
  fun pending b => (b == 13, pending && (b == 10))

def crlfPairCount : List (UInt8 × UInt8) → Nat
  | [] => 0
  | (a, b) :: ps =>
      weight ((a == 13) && (b == 10)) + crlfPairCount ps

def adjacentCRLF (xs : List UInt8) : Nat :=
  crlfPairCount (xs.zip (xs.drop 1))

def crlfBoundary (pending : Bool) : List UInt8 → Nat
  | [] => 0
  | b :: _ => weight (pending && (b == 10))

theorem run_crlf_count (pending : Bool) (xs : List UInt8) :
    (run crlf pending xs).2 =
      crlfBoundary pending xs + adjacentCRLF xs := by
  induction xs generalizing pending with
  | nil => rfl
  | cons b xs ih =>
      change
        weight (pending && (b == 10)) +
          (run crlf (b == 13) xs).2 =
        weight (pending && (b == 10)) +
          adjacentCRLF (b :: xs)
      rw [ih (b == 13)]
      cases xs <;> rfl

theorem run_crlf_false_count (xs : List UInt8) :
    (run crlf false xs).2 = adjacentCRLF xs := by
  rw [run_crlf_count]
  cases xs <;> simp [crlfBoundary, weight]

theorem run_crlf_true_count (b : UInt8) (xs : List UInt8) :
    (run crlf true (b :: xs)).2 =
      weight (b == 10) + adjacentCRLF (b :: xs) := by
  rw [run_crlf_count]
  simp [crlfBoundary]

theorem run_crlf_state_nil (pending : Bool) :
    (run crlf pending []).1 = pending := by
  rfl

theorem run_crlf_state_cons (pending : Bool)
    (b : UInt8) (xs : List UInt8) :
    (run crlf pending (b :: xs)).1 =
      ((b :: xs).getLast (by simp) == 13) := by
  induction xs generalizing pending b with
  | nil => rfl
  | cons c cs ih =>
      exact ih (b == 13) c

#print axioms run_crlf_count
#print axioms run_crlf_state_cons

end Splendida.Fold
