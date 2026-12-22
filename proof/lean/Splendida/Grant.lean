import Std

/-! Three jobs share one logical grant. Indices count arbitrations only.
    A held request means awake with a nonzero current note at each sample.
    No spacing in physical time or progress of a clock is assumed. -/
namespace Splendida.Grant

abbrev Job := Fin 3
abbrev Requests := Job → Bool

def rotate (j : Job) : Job := ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

def winner (c : Job) (r : Requests) : Option Job :=
  if r c then some c
  else if r (rotate c) then some (rotate c)
  else if r (rotate (rotate c)) then some (rotate (rotate c))
  else none

def advance (c : Job) (r : Requests) : Job :=
  match winner c r with
  | none => c
  | some j => rotate j

/-- Number of positions preceding the target in this circular search. -/
def ahead (c target : Job) : Nat := (target.val + 3 - c.val) % 3

/-- Only these nine pairs of cursor and target are enumerated. Other
    jobs' request bits, including their changes across rounds, are free. -/
private theorem cycle : ∀ c j : Job, c ≠ j →
    ahead (rotate c) j < ahead c j ∧
    (rotate c ≠ j → rotate (rotate c) = j ∧ ahead (rotate (rotate c)) j < ahead c j) := by
  decide +kernel

theorem eligible {c j : Job} {r : Requests} (h : winner c r = some j) : r j = true := by
  unfold winner at h
  split at h
  next yes => cases h; exact yes
  next =>
    split at h
    next yes => cases h; exact yes
    next =>
      split at h
      next yes => cases h; exact yes
      next => contradiction

/-- A missed request strictly reduces the number of jobs ahead of it. -/
theorem decreases {c j : Job} {r : Requests} (active : r j = true)
    (miss : winner c r ≠ some j) : ahead (advance c r) j < ahead c j := by
  have notFirst : c ≠ j := by
    intro eq
    exact miss (by simp [winner, eq, active])
  obtain ⟨first,second⟩ := cycle c j notFirst
  by_cases head : r c = true
  · simpa [advance, winner, head] using first
  have notSecond : rotate c ≠ j := by
    intro eq
    exact miss (by simp [winner, head, eq, active])
  obtain ⟨last,less⟩ := second notSecond
  by_cases middle : r (rotate c) = true
  · simpa [advance, winner, head, middle] using less
  exact (miss (by simp [winner, head, middle, last, active])).elim

theorem idle_iff (c : Job) (r : Requests) :
    winner c r = none ↔ ∀ j, r j = false := by
  constructor
  · intro idle j
    cases active : r j with
    | false => rfl
    | true =>
      have drop := decreases (c := c) active (by simp [idle])
      simp [advance, idle] at drop
  · intro empty
    simp [winner, empty]

/-- A handoff is a relation between two samples. A restore that changes
    the next sample's cursor breaks this relation at that boundary. -/
def Handoff (r : Nat → Requests) (c : Nat → Job) (n : Nat) : Prop :=
  c (n+1) = advance (c n) (r n)

def Held (r : Nat → Requests) (j : Job) (n : Nat) : Prop :=
  r n j = true ∧ r (n+1) j = true ∧ r (n+2) j = true

/-- A window needs only the two handoffs inside it. The grant occurs
    at offset 0, 1 or 2 and no later than the initial circular distance. -/
theorem within_three {r : Nat → Requests} {c : Nat → Job} {j : Job} {n : Nat}
    (held : Held r j n) (first : Handoff r c n) (second : Handoff r c (n+1)) :
    ∃ d : Fin 3, d.val ≤ ahead (c n) j ∧ winner (c (n+d.val)) (r (n+d.val)) = some j := by
  unfold Handoff at first second
  by_cases now : winner (c n) (r n) = some j
  · exact ⟨0, Nat.zero_le _, now⟩
  have one := decreases held.1 now
  rw [← first] at one
  by_cases next : winner (c (n+1)) (r (n+1)) = some j
  · exact ⟨1, show 1 ≤ ahead (c n) j by omega, next⟩
  have two := decreases held.2.1 next
  rw [← second] at two
  change ahead (c (n+2)) j < ahead (c (n+1)) j at two
  have last : winner (c (n+2)) (r (n+2)) = some j := by
    apply Decidable.byContradiction
    intro miss
    have third := decreases held.2.2 miss
    have bound : ahead (c n) j < 3 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨2, show 2 ≤ ahead (c n) j by omega, last⟩

/-- Each job supplies its current values at the instant of arbitration. -/
structure Note where
  awake : Bool
  pitch : Fin 8

abbrev Snapshot := Job → Note

def requests (v : Snapshot) : Requests :=
  fun j => (v j).awake && decide ((v j).pitch ≠ 0)

/-- External grants use 1 through 3. Grant zero has no owner. -/
def output (c : Job) (v : Snapshot) : Nat × Fin 8 :=
  match winner c (requests v) with
  | none => (0,0)
  | some j => (j.val + 1, (v j).pitch)

theorem idle (c : Job) (v : Snapshot) (noneActive : ∀ j, requests v j = false) :
    output c v = (0,0) ∧ advance c (requests v) = c := by
  simp [output, advance, (idle_iff c (requests v)).2 noneActive]

/-- Every window of an ongoing sequence contains service. The pitch may
    change between arbitrations, including for the continuously active job. -/
theorem recurring {v : Nat → Snapshot} {c : Nat → Job} {j : Job}
    (active : ∀ n, (v n j).awake = true ∧ (v n j).pitch ≠ 0)
    (moves : ∀ n, Handoff (fun k => requests (v k)) c n) (start : Nat) :
    ∃ k, start ≤ k ∧ k ≤ start + 2 ∧ output (c k) (v k) = (j.val + 1, (v k j).pitch) := by
  have ask (n : Nat) : requests (v n) j = true := by
    simp [requests, (active n).1, (active n).2]
  obtain ⟨d,_,wins⟩ := within_three (r := fun k => requests (v k)) (j := j)
    ⟨ask start,ask (start+1),ask (start+2)⟩ (moves start) (moves (start+1))
  refine ⟨start+d.val, by omega, by omega, ?_⟩
  simp only [output, wins]

#print axioms eligible
#print axioms decreases
#print axioms idle
#print axioms within_three
#print axioms recurring
end Splendida.Grant
