import Splendida.Representation

/-! First entry to a distinguished fault state is counted exactly once.
This is a property of a table, independent of its implementation.
The criterion includes seeds that cannot be reached from state zero. -/
namespace Splendida.FirstFault
open Representation Fold

variable {S : Type} [DecidableEq S]

def mark (z s : S) : Nat := if s = z then 1 else 0

/-- A single local equality forces absorption, silence after entry, and
exactly one emission on entry. -/
def Local (f : Step S) (z : S) : Prop :=
  ∀ s b, mark z s + weight (f s b).2 = mark z (f s b).1

def Whole (f : Step S) (z : S) : Prop :=
  ∀ s xs, mark z s + (run f s xs).2 = mark z (run f s xs).1

theorem iff_whole (f : Step S) (z : S) : Local f z ↔ Whole f z := by
  constructor
  · intro localEq s xs
    induction xs generalizing s with
    | nil => simp [run]
    | cons b xs ih =>
      simp only [run, ← Nat.add_assoc, localEq s b]
      exact ih (f s b).1
  · intro all s b
    simpa [run] using all s [b]

theorem absorbing {f : Step S} {z : S} (ok : Whole f z) (xs : List UInt8) :
    run f z xs = (z, 0) := by
  have h := ok z xs
  by_cases hz : (run f z xs).1 = z
  · have n : 1 + (run f z xs).2 = 1 + 0 := by simpa [mark, hz] using h
    exact Prod.ext hz (Nat.add_left_cancel n)
  · simp [mark, hz] at h

/-- Stopping at a block boundary is exact for both returned fields. -/
theorem stop {f : Step S} {z : S} (ok : Whole f z) (s : S) (xs ys : List UInt8)
    (hit : (run f s xs).1 = z) : run f s (xs ++ ys) = run f s xs := by
  rw [run_append, hit, absorbing ok]
  exact Prod.ext hit.symm (Nat.add_zero _)

/-- A one-event block from any clean seed has reached the sink. -/
theorem count_iff {f : Step S} {z : S} (ok : Whole f z) {s : S} (clean : s ≠ z)
    (xs : List UInt8) : (run f s xs).2 = 1 ↔ (run f s xs).1 = z := by
  have h := ok s xs
  by_cases final : (run f s xs).1 = z <;> simp [mark, clean, final] at h ⊢ <;> omega

def check (t : Spec) (z : State t) : Bool :=
  every (t.last.toNat+1) fun q => allBytes fun b =>
    decide (mark z q + weight (t.rule q b).2 = mark z (t.rule q b).1)

theorem check_iff (t : Spec) (z : State t) :
    check t z = true ↔ Whole t.rule z := by
  simp only [check, every_iff, bytes_iff, decide_eq_true_eq, ← iff_whole, Local]

/-- Any encoding whose complete step relation conforms to this table
inherits early stopping on all finite lists, even for unobserved seeds. -/
theorem encoded_stop (t : Spec) (z q : State t) (e : State t → UInt8)
    (op : Step UInt8) (law : check t z = true) (agrees : conforms t e op = true)
    (xs ys : List UInt8) (hit : (run op (e q) xs).1 = e z) :
    run op (e q) (xs ++ ys) = run op (e q) xs := by
  obtain ⟨_, inj, agree⟩ := agreement t e op agrees
  have step := run_encode t.rule op e agree q
  rw [step] at hit
  rw [step, step, stop ((check_iff t z).mp law) q xs ys (inj _ _ hit)]

/-- Interlock policy, zero-based state four is the fault. This checks the
actual run-length encoding. The labels' intended meanings remain external. -/
def interlock : List UInt8 :=
  [70,84,48,49,4,
   0,0,0,1,1,0,2,2,0,255,4,1,
   0,1,0,1,4,1,2,3,0,3,0,0,255,4,1,
   0,2,0,1,3,0,2,4,1,3,0,0,255,4,1,
   0,3,0,2,4,1,3,0,0,255,4,1,255,4,0]

def lastState (bytes : List UInt8) : Bool :=
  match readTable bytes with
  | none => false
  | some t => check t ⟨t.last.toNat, Nat.lt_succ_self _⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem example_ok : lastState interlock = true := by decide +kernel

#print axioms check_iff
#print axioms encoded_stop
#print axioms example_ok
end Splendida.FirstFault
