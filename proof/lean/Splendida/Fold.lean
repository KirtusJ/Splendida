import Std

namespace Splendida.Fold

/-- One input byte produces a successor state and one event bit. -/
abbrev Step (S : Type) := S → UInt8 → S × Bool

def weight : Bool → Nat
  | false => 0
  | true  => 1

/-- Mathematical streaming semantics, with an exact natural-number count. -/
def run {S : Type} (step : Step S) (s : S) :
    List UInt8 → S × Nat
  | [] => (s, 0)
  | b :: xs =>
    let p := step s b
    let q := run step p.1 xs
    (q.1, weight p.2 + q.2)

/-- The receiver's representation commutes with every single step.
    In particular, the event bit is preserved, not merely the state. -/
def Agrees {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C) : Prop :=
  ∀ (s : A) (b : UInt8),
    impl (encode s) b =
      (encode (spec s b).1, (spec s b).2)

theorem weight_le_one (e : Bool) : weight e ≤ 1 := by
  cases e <;> decide

/-- At most one event per byte. -/
theorem count_le_length {S : Type}
    (step : Step S) (s : S) (xs : List UInt8) :
    (run step s xs).2 ≤ xs.length := by
  induction xs generalizing s with
  | nil =>
    simp [run]
  | cons b xs ih =>
    simp only [run, List.length_cons]
    calc
      _ ≤ 1 + xs.length :=
        Nat.add_le_add (weight_le_one (step s b).2)
          (ih (step s b).1)
      _ = xs.length + 1 := Nat.add_comm _ _

/-- Splitting the input threads the state and adds the two counts. -/
theorem run_append {S : Type}
    (step : Step S) (s : S) (xs ys : List UInt8) :
    run step s (xs ++ ys) =
      ((run step (run step s xs).1 ys).1,
       (run step s xs).2 + (run step (run step s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil =>
    simp [run]
  | cons b xs ih =>
    simp [run, ih, Nat.add_assoc]

/-- Forward simulation from a represented initial state.
    No injectivity, finiteness, or reachability hypothesis is needed. -/
theorem run_encode {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C)
    (h : Agrees spec impl encode)
    (s : A) (xs : List UInt8) :
    run impl (encode s) xs =
      (encode (run spec s xs).1, (run spec s xs).2) := by
  unfold Agrees at h
  induction xs generalizing s with
  | nil =>
    simp [run]
  | cons b xs ih =>
    simp only [run, h, ih]

/-- Arbitrary initially agreed states, including nonzero initial phases. -/
theorem run_correct {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C)
    (h : Agrees spec impl encode)
    (s : A) (c : C) (initial : c = encode s)
    (xs : List UInt8) :
    run impl c xs =
      (encode (run spec s xs).1, (run spec s xs).2) := by
  rw [initial]
  exact run_encode spec impl encode h s xs

/-- An existing accumulated count is preserved by simulation as well. -/
theorem count_correct {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C)
    (h : Agrees spec impl encode)
    (s : A) (c : C) (initial : c = encode s)
    (xs : List UInt8) (prior : Nat) :
    prior + (run impl c xs).2 =
      prior + (run spec s xs).2 := by
  rw [run_correct spec impl encode h s c initial xs]

/-- Reverse identification of the abstract successor requires
    injectivity on the abstract state domain. -/
theorem identify_final {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C)
    (h : Agrees spec impl encode)
    (inj : ∀ x y : A, encode x = encode y → x = y)
    (s t : A) (c : C) (initial : c = encode s)
    (xs : List UInt8)
    (observed : (run impl c xs).1 = encode t) :
    (run spec s xs).1 = t := by
  apply inj
  rw [run_correct spec impl encode h s c initial xs] at observed
  exact observed

#print axioms count_le_length
#print axioms run_append
#print axioms run_encode
#print axioms identify_final

end Splendida.Fold
