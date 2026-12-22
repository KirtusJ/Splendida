import Splendida.Circuit

namespace CircuitTests
open Splendida.Circuit

inductive Gate where | sense | carry | merge
  deriving DecidableEq

-- Calls 0 and 2 are identical. Independent call 1 can move ahead of both.
private def src : Graph Gate 1 4 where
  node i :=
    if i = 1 then ⟨.carry, .literal 3, .narrow (.reg 0)⟩
    else if i = 3 then ⟨.merge, .next 2, .narrow (.pulse 1)⟩
    else ⟨.sense, .reg 0, .event⟩
  next _ := .next 3
  outputs := [.pulse 0, .next 1, .pulse 2, .next 2, .pulse 3, .reg 0, .literal 7]

private def dst : Graph Gate 1 3 where
  node i :=
    if i = 0 then ⟨.carry, .literal 3, .narrow (.reg 0)⟩
    else if i = 1 then ⟨.sense, .reg 0, .event⟩
    else ⟨.merge, .next 1, .narrow (.pulse 0)⟩
  next _ := .next 2
  outputs := [.pulse 1, .next 0, .pulse 1, .next 1, .pulse 2, .reg 0, .literal 7]

private def route (i : Fin 4) : Fin 3 := if i = 1 then 0 else if i = 3 then 2 else 1

theorem shared : Substitution src dst route := by
  constructor
  · unfold Ordered; decide +kernel
  · unfold Ordered; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

-- The same routing works for any gate meanings used consistently.
theorem interchangeable (tables : Gate → Table) :
    run (step tables src) = run (step tables dst) :=
  run_eq shared (fun _ _ _ => rfl)

private def op : Gate → Table
  | .sense => fun q x => (if x = 255 then 7 else q, x == 255)
  | .carry => fun q x => (q, x == 0)
  | .merge => fun q x => (if x = 1 then q else 2, x == 1)

private def trace {n : Nat} (net : Graph Gate 1 n) :=
  let got := run (step op net) (fun _ => 0) [255,7]
  (got.1 0,got.2)

-- The first projection becomes the next register. The penultimate one is the old register.
example : trace src = (2, [[7,1,3,1,7,1,0,7], [2,0,3,0,7,0,7,7]]) := by decide +kernel
example : trace src = trace dst := by decide +kernel

-- These alter the pair member, the unrestricted event, or projection order.
private def swapped : Graph Gate 1 3 :=
  { dst with node := fun i =>
      if i = 2 then ⟨.merge, .next 1, .narrow (.next 0)⟩ else dst.node i }

private def truncated : Graph Gate 1 3 :=
  { dst with node := fun i =>
      if i = 1 then ⟨.sense, .reg 0, .narrow (.literal 7)⟩ else dst.node i }

private def reversed : Graph Gate 1 3 := { dst with outputs := dst.outputs.reverse }

private theorem impossible {net : Graph Gate 1 3} (different : trace src ≠ trace net)
    (ρ : Fin 4 → Fin 3) : ¬ Substitution src net ρ := by
  intro w
  have same : run (step op src) = run (step op net) := run_eq w (fun _ _ _ => rfl)
  apply different
  unfold trace
  rw [same]

example : ∀ ρ, ¬ Substitution src swapped ρ := impossible (by decide +kernel)
example : ∀ ρ, ¬ Substitution src truncated ρ := impossible (by decide +kernel)
example : ∀ ρ, ¬ Substitution src reversed ρ := impossible (by decide +kernel)

private def selfReference : Graph Gate 1 3 :=
  { dst with node := fun i =>
      if i = 0 then ⟨.carry, .pulse 0, .event⟩ else dst.node i }

example : ¬ Ordered selfReference := by unfold Ordered; decide +kernel

private def old : Option CacheEntry := some ⟨0,7,(0,false)⟩
example : Valid (op .sense) none := True.intro
example : Valid (op .sense) old := rfl
example : cached (op .sense) old 0 7 = ((0,false),old) := by decide +kernel
example : (cached (op .sense) old 1 7).1 = (1,false) := by decide +kernel
example : (cached (op .sense) old 0 255).1 = (7,true) := by decide +kernel

-- Even an exact key cannot rescue an entry whose value belongs to a different gate.
example : (cached (op .merge) old 0 7).1 ≠ op .merge 0 7 := by decide +kernel

#print axioms shared
#print axioms interchangeable
end CircuitTests
