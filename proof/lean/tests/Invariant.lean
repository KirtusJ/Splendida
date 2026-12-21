import Splendida.Invariant
open Splendida.Invariant

private def realStep : Nat → Outcome Nat
  | 0 => .both 1 2
  | 1 => .stop
  | _ => .error

private def omitted : Nat → Outcome Nat
  | 0 => .one 1
  | n => realStep n

example : check realStep 0 [0, 1] = false := by decide +kernel
example : check realStep 0 [0, 1, 2] = false := by decide +kernel
example : check omitted 0 [0, 1] = true := by decide +kernel
example : check realStep 1 [1, 1] = true := by decide +kernel
example : check realStep 1 [1, 2] = false := by decide +kernel
example : check (fun x : Nat => .one x) 0 [0] = true := by decide +kernel

-- The missing branch prevents even identity simulation, regardless of safety.
example : ¬ (∀ x ∈ [0, 1], ∀ y, Edge realStep x y → Edge omitted x y) := by
  intro h
  have bad := h 0 (by simp) 2 (by unfold Edge; decide +kernel)
  exact (by unfold Edge; decide +kernel : ¬ Edge omitted 0 2) bad

-- Removing either member of a disconnected cycle separately breaks
-- closure, even though removing both preserves closure.
private def extra : Nat → Outcome Nat
  | 1 => .one 2
  | 2 => .one 1
  | _ => .stop

example : check extra 0 [0,1,2] = true := by decide +kernel
example : check extra 0 [0,1] = false := by decide +kernel
example : check extra 0 [0,2] = false := by decide +kernel
example : check extra 0 [0] = true := by decide +kernel
example : justified extra [0] [0,1,2] = false := by decide +kernel
example : justified extra [1] [2,1] = false := by decide +kernel
example : justified extra [1] [1] = true := by decide +kernel
example : justified extra [1] [1,2,2] = true := by decide +kernel
example : ∀ s, s ∈ [1,2,2] ↔ Reach (Edge extra) 1 s :=
  exactReach (by decide +kernel) (by decide +kernel)

#print axioms Splendida.Invariant.exactReach
#print axioms Splendida.Invariant.checkIff
#print axioms Splendida.Invariant.sound
#print axioms Splendida.Invariant.exactList
#print axioms Splendida.Invariant.transfer
