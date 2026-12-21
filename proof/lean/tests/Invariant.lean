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

#print axioms Splendida.Invariant.checkIff
#print axioms Splendida.Invariant.sound
#print axioms Splendida.Invariant.exactList
#print axioms Splendida.Invariant.transfer
