import Splendida.Switch
import Splendida.Blocks

open Splendida Splendida.Switch Splendida.BlockComment

/-- The scanner permits any sequence of independently represented pieces,
    even empty ones. The bound depends only on the flattened input. -/
theorem blocks_join (ps : List (Piece receiver)) (s : Fin 4) :
    let xs := ps.flatMap Piece.input
    let result := Fold.run step s xs
    collect ps (phase s) = some (phase result.1, result.2) ∧
    4 * result.2 + result.1.val ≤ xs.length + s.val := by
  intro xs result
  rw [same_run, Fold.run_encode _ _ _ meaning]
  exact ⟨rfl, run_progress s xs⟩

/-- A prefix "/" followed by "*/". Copying the first implementation's
    raw state two as the second's abstract state two changes the result. -/
example : (Fold.run step 0 [47]).1 = 1 ∧
    Fold.run step 1 [42,47] = (2,0) ∧ Fold.run step 2 [42,47] = (0,1) := by
  decide +kernel

#print axioms blocks_join
