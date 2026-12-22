import Std

/-! Two eight-state counters against an abstract rack-aware frame parser.
    Only the parser stops at the first error. Both counters consume the
    entire input, including the offending byte and any suffix. -/

namespace RackPair

abbrev State := Fin 8
abbrev Step := State → UInt8 → State × Bool
abbrev Parser (Phase : Type) := Phase → UInt8 → Option (Phase × Bool)

def event (flag : Bool) : Nat := if flag then 1 else 0

def run (step : Step) : State → List UInt8 → State × Nat
  | s, [] => (s, 0)
  | s, b :: bs =>
    let edge := step s b
    let rest := run step edge.1 bs
    (rest.1, event edge.2 + rest.2)

/-- The parser records one event on the last byte of each ordinary frame.
    Failure contributes zero and discards the entire remaining suffix. -/
def scan {P : Type} (next : Parser P) : P → List UInt8 → Option P × Nat
  | p, [] => (some p, 0)
  | p, b :: bs =>
    match next p b with
    | none => (none, 0)
    | some (q, flag) =>
      let rest := scan next q bs
      (rest.1, event flag + rest.2)

/-- Obligations for a concrete pair. Live need only cover reachable triples.
    The other machine is unconstrained on and after the failing byte. -/
structure Contract (P : Type) where
  next : Parser P
  left : Step
  right : Step
  badL : State
  badR : State
  Live : P → State → State → Prop
  healthy : ∀ {p a b}, Live p a b → a ≠ badL ∧ b ≠ badR
  quietL : ∀ x, left badL x = (badL, false)
  quietR : ∀ x, right badR x = (badR, false)
  good : ∀ {p a b x q flag}, Live p a b → next p x = some (q, flag) →
    (left a x).2 = flag ∧ (right b x).2 = flag ∧
    Live q (left a x).1 (right b x).1
  fail : ∀ {p a b x}, Live p a b → next p x = none →
    left a x = (badL, false) ∨ right b x = (badR, false)

theorem trapped {step : Step} {bad : State}
    (h : ∀ x, step bad x = (bad, false)) (xs : List UInt8) :
    run step bad xs = (bad, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [run, h, ih, event]

private theorem minShift (t i j : Nat) :
    min (t + i) (t + j) = t + min i j := by
  rcases Nat.le_total i j with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.add_le_add_left h t)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.add_le_add_left h t)]

variable {P : Type} (c : Contract P)

/-- From any related live triple, the minimum counts complete frames up
    to the first failure. A failure also leaves permanent evidence in
    at least one terminal state. -/
theorem paired {p : P} {a b : State} (live : c.Live p a b) (xs : List UInt8) :
    min (run c.left a xs).2 (run c.right b xs).2 = (scan c.next p xs).2 ∧
    match (scan c.next p xs).1 with
    | none => (run c.left a xs).1 = c.badL ∨ (run c.right b xs).1 = c.badR
    | some q => c.Live q (run c.left a xs).1 (run c.right b xs).1 := by
  induction xs generalizing p a b with
  | nil => exact ⟨rfl, live⟩
  | cons x xs ih =>
    cases edge : c.next p x with
    | none =>
      rcases c.fail live edge with h | h
      · simp [run, scan, edge, h, trapped c.quietL, event]
      · simp [run, scan, edge, h, trapped c.quietR, event]
    | some out =>
      rcases out with ⟨q, flag⟩
      obtain ⟨hl, hr, related⟩ := c.good live edge
      have tail := ih related
      simp only [run, scan, edge, hl, hr, minShift]
      exact ⟨congrArg (fun n => event flag + n) tail.1, tail.2⟩

theorem minimum {p : P} {a b : State} (live : c.Live p a b) (xs : List UInt8) :
    min (run c.left a xs).2 (run c.right b xs).2 = (scan c.next p xs).2 :=
  (paired c live xs).1

/-- Whole-input recognition additionally needs an end-of-frame test on
    related states. Requiring both live prevents accepting an invalid suffix. -/
theorem whole (boundary : P → Prop) (joint : State → State → Prop)
    (recognize : ∀ {q u v}, c.Live q u v → (joint u v ↔ boundary q))
    {p : P} {a b : State} (live : c.Live p a b) (xs : List UInt8) :
    ((run c.left a xs).1 ≠ c.badL ∧ (run c.right b xs).1 ≠ c.badR ∧
      joint (run c.left a xs).1 (run c.right b xs).1) ↔
    match (scan c.next p xs).1 with
    | none => False
    | some q => boundary q := by
  have h := (paired c live xs).2
  cases stop : (scan c.next p xs).1 with
  | none =>
    rw [stop] at h
    constructor
    · rintro ⟨l, r, _⟩
      exact Or.elim h l r
    · exact False.elim
  | some q =>
    rw [stop] at h
    obtain ⟨l, r⟩ := c.healthy h
    exact ⟨fun hit => (recognize h).mp hit.2.2,
      fun hit => ⟨l, r, (recognize h).mpr hit⟩⟩

#print axioms minimum
#print axioms whole
end RackPair
