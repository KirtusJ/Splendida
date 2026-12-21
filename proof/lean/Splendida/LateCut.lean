import Splendida.Feedback

/-! Two clocks. One branch has period 4 with increment at step 4.
    The other gets one initial credit then increments at 1 modulo 5.
    The first ambiguous equal-length, equal-count cut is at byte 21. -/
namespace Splendida.LateCut
open Traverse ControlBound Feedback

def side : Bytes → Bool
  | [] => false
  | x::_ => if x = 0 then false else true

def score : Bytes → Nat
  | [] => 0
  | x::xs => if x = 0 then xs.length / 4 else 1 + (xs.length+4) / 5

theorem common (u v : Bytes) (l : u.length = v.length)
    (s : side u = side v) : future score u = future score v := by
  funext w
  cases u <;> cases v <;> simp [side, future, score] at l s ⊢
  rename_i x xs y ys
  by_cases x0 : x = 0 <;> by_cases y0 : y = 0 <;> simp_all

theorem early (u v : Bytes) (len : u.length = v.length)
    (small : u.length ≤ 20) (rep : score u = score v) :
    future score u = future score v := by
  apply common u v len
  cases u <;> cases v <;> simp [side,score] at len small rep ⊢
  rename_i x xs y ys
  by_cases x0 : x = 0 <;> by_cases y0 : y = 0 <;> simp [x0,y0] at rep ⊢ <;> omega

theorem labels : Names score Bool := by
  refine ⟨side, ?_⟩
  intro u v len rep
  refine ⟨common u v len,?_⟩
  intro same
  have later := congrFun same (List.replicate 20 0)
  cases u <;> cases v <;> simp [side,score,future] at len later rep ⊢
  rename_i x xs y ys
  by_cases x0 : x = 0 <;> by_cases y0 : y = 0 <;>
    simp [x0,y0] at rep later ⊢ <;> omega

theorem two : Implements score Bool := sufficient labels

def u₀ : Bytes := 0 :: List.replicate 20 0
def u₁ : Bytes := 1 :: List.replicate 20 0

theorem first : u₀.length = 21 ∧ u₁.length = 21 ∧ score u₀ = score u₁ ∧
    score (u₀++[0]) ≠ score (u₁++[0]) := by decide

theorem not_one : ¬Implements score Unit := by
  rintro ⟨T,d,h⟩
  have e : d.report u₀ = d.report u₁ := by rw [h,h]; exact first.2.2.1
  have x := d.continue_eq u₀ u₁ (by decide) e (Subsingleton.elim _ _) [0]
  rw [h,h] at x
  exact first.2.2.2 x

/-! Link the abstract calculation to the literal ten-row policy. -/
def literal : Bytes :=
  [70,84,48,49,9,0,1,0,255,5,1,255,2,0,255,3,0,255,4,0,255,1,1,255,6,1,255,7,0,255,8,0,255,9,0,255,5,0]

def parsed := (Representation.readTable literal).get (by decide)

theorem reads : Representation.readTable literal = some parsed := by rfl

def rest (q : Fin 10) (xs : Bytes) := (Fold.run parsed.rule q xs).2

theorem cycles (xs : Bytes) :
    rest 1 xs = xs.length / 4 ∧
    rest 2 xs = (xs.length+1) / 4 ∧
    rest 3 xs = (xs.length+2) / 4 ∧
    rest 4 xs = (xs.length+3) / 4 ∧
    rest 5 xs = (xs.length+4) / 5 ∧
    rest 6 xs = xs.length / 5 ∧
    rest 7 xs = (xs.length+1) / 5 ∧
    rest 8 xs = (xs.length+2) / 5 ∧
    rest 9 xs = (xs.length+3) / 5 := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    change 0 + rest 2 bs = _ ∧ 0 + rest 3 bs = _ ∧ 0 + rest 4 bs = _ ∧ 1 + rest 1 bs = _ ∧
      1 + rest 6 bs = _ ∧ 0 + rest 7 bs = _ ∧ 0 + rest 8 bs = _ ∧ 0 + rest 9 bs = _ ∧ 0 + rest 5 bs = _
    simp only [List.length_cons]
    omega

theorem semantics : count parsed = score := by
  funext w
  cases w with
  | nil => rfl
  | cons b bs =>
    have start : parsed.rule 0 b = if b ≤ 0 then (1,false) else (5,true) := by rfl
    have le : b ≤ 0 ↔ b = 0 := by
      change b.toNat ≤ 0 ↔ b = 0
      rw [Nat.le_zero]
      exact ⟨fun h => by simpa only [UInt8.ofNat_toNat] using congrArg UInt8.ofNat h, fun e => by rw [e]; rfl⟩
    have h := cycles bs
    simp only [count,score,Fold.run,start,le]
    split
    · change 0 + rest 1 bs = _
      exact (Nat.zero_add _).trans h.1
    · change 1 + rest 5 bs = _
      rw [h.2.2.2.2.1]

#print axioms semantics
#print axioms early
#print axioms two
#print axioms not_one
end Splendida.LateCut
