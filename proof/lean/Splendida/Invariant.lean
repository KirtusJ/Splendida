/- A proof rule for finite lists, independent of any instruction set.
   This file needs only Lean's core library. -/
import Init

namespace Splendida.Invariant

inductive Outcome (S : Type) where
  | error
  | stop
  | one (x : S)
  | both (x y : S)

variable {S : Type}

def targets : Outcome S → List S
  | .error | .stop => []
  | .one x => [x]
  | .both x y => [x, y]

def inspect [DecidableEq S] (inv : List S) : Outcome S → Bool
  | .error => false
  | .stop => true
  | .one x => decide (x ∈ inv)
  | .both x y => decide (x ∈ inv) && decide (y ∈ inv)

def check [DecidableEq S] (step : S → Outcome S) (start : S) (inv : List S) : Bool :=
  decide (start ∈ inv) && inv.all (fun s => inspect inv (step s))

def Edge (step : S → Outcome S) (x y : S) : Prop :=
  y ∈ targets (step x)

inductive Reach (r : S → S → Prop) (start : S) : S → Prop where
  | here : Reach r start start
  | advance {x y} : Reach r start x → r x y → Reach r start y

def Closed (step : S → Outcome S) (start : S) (inv : List S) : Prop :=
  start ∈ inv ∧ ∀ x ∈ inv, step x ≠ .error ∧ ∀ y, Edge step x y → y ∈ inv

theorem inspectIff [DecidableEq S] (inv : List S) (o : Outcome S) :
    inspect inv o = true ↔ o ≠ .error ∧ ∀ y ∈ targets o, y ∈ inv := by
  cases o <;> simp [inspect, targets]

theorem checkIff [DecidableEq S] (step : S → Outcome S) (start : S) (inv : List S) :
    check step start inv = true ↔ Closed step start inv := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, inspectIff,
    Closed, Edge]

/-- All finite prefixes, including the one consisting of the initial state alone. -/
theorem sound [DecidableEq S] {step : S → Outcome S} {start : S} {inv : List S}
    (ok : check step start inv = true) {x : S} (path : Reach (Edge step) start x) :
    x ∈ inv ∧ step x ≠ .error := by
  have closed := (checkIff ..).mp ok
  have mem : x ∈ inv := by
    induction path with
    | here => exact closed.1
    | advance _ h ih => exact (closed.2 _ ih).2 _ h
  exact ⟨mem, (closed.2 x mem).1⟩

/-- If the reachable states are exactly a list, the list works precisely
    when no reachable state is an error. It need not fit a particular buffer. -/
theorem exactList [DecidableEq S] (step : S → Outcome S) (start : S) (inv : List S)
    (exactly : ∀ x, x ∈ inv ↔ Reach (Edge step) start x) :
    check step start inv = true ↔
      ∀ x, Reach (Edge step) start x → step x ≠ .error := by
  constructor
  · exact fun ok _ path => (sound ok path).2
  · intro safe
    apply (checkIff ..).mpr
    refine ⟨(exactly _).mpr .here, ?_⟩
    intro x hx
    have path := (exactly _).mp hx
    exact ⟨safe _ path, fun _ edge => (exactly _).mpr (.advance path edge)⟩

/-- An independent test of discovery order. A listed state must already be
    known, either initially or via a previously listed predecessor. No
    uniqueness or ordering between siblings is needed. Alone this says
    nothing about errors or omitted states. -/
def justified [DecidableEq S] (step : S → Outcome S) : List S → List S → Bool
  | _, [] => true
  | seen, x :: xs =>
    decide (x ∈ seen) && justified step (targets (step x) ++ seen) xs

theorem entryReach [DecidableEq S] {step : S → Outcome S} {start : S}
    {seen inv : List S} (known : ∀ x ∈ seen, Reach (Edge step) start x)
    (ok : justified step seen inv = true) :
    ∀ x ∈ inv, Reach (Edge step) start x := by
  induction inv generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [justified, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hx := known x ok.1
    have more : ∀ y ∈ targets (step x) ++ seen, Reach (Edge step) start y := by
      intro y mem
      rcases List.mem_append.mp mem with edge | old
      · exact .advance hx edge
      · exact known y old
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hx
    · exact ih more ok.2 y tail

theorem exactReach [DecidableEq S] {step : S → Outcome S} {start : S} {inv : List S}
    (accepted : check step start inv = true) (order : justified step [start] inv = true)
    (x : S) : x ∈ inv ↔ Reach (Edge step) start x := by
  have seed : ∀ y ∈ [start], Reach (Edge step) start y := by
    intro y mem
    have e : y = start := List.mem_singleton.mp mem
    exact e.symm ▸ (Reach.here : Reach (Edge step) start start)
  exact ⟨entryReach seed order x, fun path => (sound accepted path).1⟩

/-- The external model supplies *all* concrete steps and a local simulation
    argument. These hypotheses are not conclusions of the checker. -/
theorem transfer [DecidableEq S] {C : Type} {step : S → Outcome S} {start : S}
    {inv : List S} (ok : check step start inv = true)
    (exec : C → C → Prop) (rep : C → S → Prop) (safe : C → Prop) {initial : C}
    (begins : rep initial start)
    (sim : ∀ c s, rep c s → s ∈ inv → step s ≠ .error →
      safe c ∧ ∀ d, exec c d → ∃ t, Edge step s t ∧ rep d t)
    {c : C} (path : Reach exec initial c) :
    safe c ∧ ∃ s, s ∈ inv ∧ rep c s := by
  have relates : ∃ s, Reach (Edge step) start s ∧ rep c s := by
    induction path with
    | here => exact ⟨start, .here, begins⟩
    | advance _ edge ih =>
      obtain ⟨s, pre, rel⟩ := ih
      obtain ⟨mem, good⟩ := sound ok pre
      obtain ⟨t, next, rel'⟩ := (sim _ s rel mem good).2 _ edge
      exact ⟨t, .advance pre next, rel'⟩
  obtain ⟨s, pre, rel⟩ := relates
  obtain ⟨mem, good⟩ := sound ok pre
  exact ⟨(sim _ s rel mem good).1, s, mem, rel⟩

end Splendida.Invariant
