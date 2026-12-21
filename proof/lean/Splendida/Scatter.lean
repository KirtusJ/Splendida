import Splendida.Fold

namespace Splendida.Scatter

open Splendida.Fold

/-- Absolute input indices of event-producing bytes, in encounter order.
    The first byte has index `base`, whether or not it emits an event. -/
def positions {S : Type} (rule : Step S) (s : S) (base : Nat) :
    List UInt8 → List Nat
  | [] => []
  | b :: xs =>
    let p := rule s b
    let rest := positions rule p.1 (base + 1) xs
    if p.2 then base :: rest else rest

@[simp]
theorem positions_nil {S : Type}
    (rule : Step S) (s : S) (base : Nat) :
    positions rule s base [] = [] := by
  rfl

/-- The existing streaming count is the length projection of the trace. -/
theorem positions_length {S : Type}
    (rule : Step S) (s : S) (base : Nat) (xs : List UInt8) :
    (positions rule s base xs).length = (run rule s xs).2 := by
  induction xs generalizing s base with
  | nil =>
    simp [positions, run]
  | cons b xs ih =>
    cases he : (rule s b).2 <;>
      simp [positions, run, he, weight, ih, Nat.add_comm]

/-- At most one position is emitted per input byte. -/
theorem positions_length_le {S : Type}
    (rule : Step S) (s : S) (base : Nat) (xs : List UInt8) :
    (positions rule s base xs).length ≤ xs.length := by
  rw [positions_length]
  exact count_le_length rule s xs

/-- Changing the absolute origin translates every emitted index,
    without changing the event decisions or their order. -/
theorem positions_shift {S : Type}
    (rule : Step S) (s : S) (base delta : Nat) (xs : List UInt8) :
    positions rule s (base + delta) xs =
      (positions rule s base xs).map (fun i => i + delta) := by
  induction xs generalizing s base with
  | nil =>
    simp [positions]
  | cons b xs ih =>
    have shift : base + delta + 1 = base + 1 + delta := by
      omega
    cases he : (rule s b).2 <;>
      simp [positions, he, shift, ih]

/-- Splitting the input preserves the exact ordered trace.
    The second segment starts in the first segment's final state
    and at its exclusive input end, not at its event count. -/
theorem positions_append {S : Type}
    (rule : Step S) (s : S) (base : Nat) (xs ys : List UInt8) :
    positions rule s base (xs ++ ys) =
      positions rule s base xs ++
      positions rule (run rule s xs).1 (base + xs.length) ys := by
  induction xs generalizing s base with
  | nil =>
    simp [positions, run]
  | cons b xs ih =>
    have advance : base + 1 + xs.length = base + (xs.length + 1) := by
      omega
    cases he : (rule s b).2 <;>
      simp [positions, run, he, ih, advance]

/-- Single-step agreement lifts to equality of the entire ordered
    event-index trace from any represented initial state and origin. -/
theorem positions_encode {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C)
    (h : Agrees spec impl encode)
    (s : A) (base : Nat) (xs : List UInt8) :
    positions impl (encode s) base xs =
      positions spec s base xs := by
  unfold Agrees at h
  induction xs generalizing s base with
  | nil =>
    simp [positions]
  | cons b xs ih =>
    simp only [positions, h, ih]

/-- Exact trace agreement from an explicitly supplied, agreed initial
    implementation state, including nonzero initial phases and origins. -/
theorem positions_correct {A C : Type}
    (spec : Step A) (impl : Step C) (encode : A → C)
    (h : Agrees spec impl encode)
    (s : A) (c : C) (initial : c = encode s)
    (base : Nat) (xs : List UInt8) :
    positions impl c base xs = positions spec s base xs := by
  subst c
  exact positions_encode spec impl encode h s base xs

end Splendida.Scatter
