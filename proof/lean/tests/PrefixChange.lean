import Splendida.PrefixChange
import Splendida.Adjacent

namespace Splendida.PrefixChange.Tests
open Fold

/-- Also count CR followed by '!'. The past contains two CRLF pairs and
    ends in a third CR. Its five bytes visit only two distinct edges. -/
private def broader : Step Bool :=
  fun pending x => (x == 13, pending && (x == 10 || x == 33))

private def past : List UInt8 := [13,10,13,10,13]

theorem changed_future :
    (observed crlf false past).length = 2 ∧
    check crlf broader some false false (observed crlf false past) = true ∧
    run crlf false past = (true,2) ∧
    run crlf false (past ++ [33]) = (false,2) ∧
    run broader false (past ++ [33]) = (false,3) ∧
    check crlf broader some false false (observed crlf false (past ++ [33])) = false := by
  decide +kernel

theorem continue_broader (ys : List UInt8) :
    trace broader false (past ++ ys) = trace crlf false past ++ trace broader true ys ∧
    run broader false (past ++ ys) = ((run broader true ys).1, 2 + (run broader true ys).2) ∧
    observed broader false (past ++ ys) =
      track broader true (project some (observed crlf false past)) ys :=
  resume crlf broader some false false true past ys changed_future.2.1 rfl

-- Two alternating states can merge. Reaching state 2 would need a mapping
-- for it, even if byte 255 were the last byte of the prefix.
private def alternating : Step (Fin 3) :=
  fun s x => (if x == 255 then 2 else if s == 0 then 1 else 0, x == 7)

private def merged : Step Unit := fun _ x => ((), x == 7 || x == 8)
private def third : Step Bool := fun _ x => (false, x == 7 || x == 8 || x == 9)
private def partialMap (s : Fin 3) : Option Unit := if s == 2 then none else some ()
private def again (_ : Unit) : Option Bool := some false
private def seen := observed alternating 0 [7,7,7]

theorem partial_merge :
    partialMap 2 = none ∧ seen.length = 2 ∧ project partialMap seen = [((),7)] ∧
    check alternating merged partialMap 0 () seen = true ∧
    check merged third again () false (project partialMap seen) = true ∧
    check alternating merged partialMap 0 () (observed alternating 0 [7,255]) = false := by
  decide +kernel

theorem composed :
    check alternating third (fun a => (partialMap a).bind again) 0 false seen = true :=
  compose alternating merged third partialMap again 0 () false seen
    partial_merge.2.2.2.1 partial_merge.2.2.2.2.1

theorem checkpoints :
    migrate alternating merged partialMap 0 () seen (1,3) = some (((),3),[((),7)]) ∧
    migrate alternating merged partialMap 0 () [] (0,0) = some (((),0),[]) ∧
    migrate crlf broader some false true [] (false,0) = none ∧
    migrate alternating merged partialMap 0 () (observed alternating 0 [7,255]) (2,1) = none := by
  decide +kernel

private def onByte (target : UInt8) : Step Unit := fun _ x => ((), x == target)

/-- Equal totals and equal endpoints can hide a displaced event. Omitting
    every edge makes the candidate pass, exposing the history premise. -/
theorem displaced :
    run (onByte 65) () [65,66] = run (onByte 66) () [65,66] ∧
    trace (onByte 65) () [65,66] = [true,false] ∧
    trace (onByte 66) () [65,66] = [false,true] ∧
    check (onByte 65) (onByte 66) some () () [] = true ∧
    check (onByte 65) (onByte 66) some () () (observed (onByte 65) () [65,66]) = false := by
  decide +kernel

private def quiet : Step Unit := fun _ _ => ((),false)
private def toggle : Step Bool := fun s x => (!s, s && x == 1)

/-- Even the complete event trace and the final reset agree. Nevertheless
    a single old state would have to map to false, true and false in turn. -/
theorem needs_split :
    trace quiet () [0,0] = trace toggle false [0,0] ∧
    run toggle false [0,0] = (false,0) ∧
    ∀ m : Unit → Option Bool, check quiet toggle m () false (observed quiet () [0,0]) = false := by
  refine ⟨rfl,rfl,?_⟩
  intro m
  apply Bool.eq_false_iff.mpr
  intro ok
  have cuts := ((all_cuts ..).mp ok).2
  have zero : m () = some false := cuts [] [0,0] rfl
  have one : m () = some true := cuts [0] [0] rfl
  rw [zero] at one
  contradiction

#print axioms changed_future
#print axioms continue_broader
#print axioms partial_merge
#print axioms composed
#print axioms checkpoints
#print axioms displaced
#print axioms needs_split
end Splendida.PrefixChange.Tests
