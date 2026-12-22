import Splendida.Grant

namespace GrantTests
open Splendida.Grant

-- A sleeping job with a note and an awake job at rest both yield.
-- Selection wraps to cursor zero after the third job wins.
private def mixed : Snapshot := fun j =>
  if j = 0 then ⟨false,7⟩ else if j = 1 then ⟨true,0⟩ else ⟨true,5⟩

example : output 0 mixed = (3,5) ∧ advance 0 (requests mixed) = 0 := by decide +kernel

private def resting : Snapshot := fun _ => ⟨true,0⟩
example : output 2 resting = (0,0) ∧ advance 2 (requests resting) = 2 := by decide +kernel

private def allOn : Nat → Requests := fun _ _ => true
private def roundRobin (n : Nat) : Job := ⟨n % 3,Nat.mod_lt _ (by decide)⟩

-- Target 2 needs the third sample, even without any change to demand.
theorem tight :
    Held allOn 2 0 ∧ Handoff allOn roundRobin 0 ∧ Handoff allOn roundRobin 1 ∧
    winner (roundRobin 0) (allOn 0) = some 0 ∧
    winner (roundRobin 1) (allOn 1) = some 1 ∧
    winner (roundRobin 2) (allOn 2) = some 2 := by
  unfold Held Handoff
  decide +kernel

-- Restore the original cursor before the third arbitration. The first
-- handoff was correct, but the owner sequence becomes 0,1,0.
private def restored (n : Nat) : Job := if n = 1 then 1 else 0

theorem one_reset :
    Held allOn 2 0 ∧ Handoff allOn restored 0 ∧ ¬ Handoff allOn restored 1 ∧
    ∀ d : Fin 3, winner (restored d.val) (allOn d.val) ≠ some 2 := by
  unfold Held Handoff
  decide +kernel

-- With arbitrary fresh cursors, repeatedly picking zero can starve job 2.
theorem pinned (n : Nat) :
    allOn n 2 = true ∧ winner 0 (allOn n) = some 0 ∧ advance 0 (allOn n) ≠ 0 := by
  change true = true ∧ winner 0 (fun _ => true) = some 0 ∧ advance 0 (fun _ => true) ≠ 0
  decide +kernel

-- Drop only continuity. At even arbitrations everybody requests from
-- cursor 1. At odd arbitrations only job 0 requests from cursor 2.
private def pulse (n : Nat) : Requests :=
  if n % 2 = 0 then fun _ => true else fun j => decide (j = 0)

private def alternating (n : Nat) : Job := if n % 2 = 0 then 1 else 2

theorem interrupted (n : Nat) :
    Handoff pulse alternating n ∧
    winner (alternating n) (pulse n) ≠ some 2 ∧
    pulse (2*n) 2 = true ∧ pulse (2*n+1) 2 = false := by
  have even : (2*n) % 2 = 0 := by omega
  have odd : (2*n+1) % 2 ≠ 0 := by omega
  by_cases h : n % 2 = 0
  · have step : (n+1) % 2 ≠ 0 := by omega
    simp only [Handoff, pulse, alternating, if_pos even, if_neg odd, if_pos h, if_neg step]
    decide +kernel
  · have step : (n+1) % 2 = 0 := by omega
    simp only [Handoff, pulse, alternating, if_pos even, if_neg odd, if_neg h, if_pos step]
    decide +kernel

#print axioms tight
#print axioms one_reset
#print axioms pinned
#print axioms interrupted
end GrantTests
