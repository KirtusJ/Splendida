import Splendida.Cursor

/-! ER01's register-only traversal increments the pointer and decrements the
    length. Relate its wrapping counters to the indexed loop, including the
    possible pointer wrap *after* the final byte. -/
namespace Splendida.Countdown
open Cursor

structure Position (σ : Type) where
  ptr : Nat
  left : Nat
  count : Nat
  st : σ
  trace : List Nat

variable {σ : Type}

def advancePtr (body : Fold.Step σ) (mem : Nat → UInt8)
    (c : Position σ) : Position σ :=
  let v := body c.st (mem c.ptr)
  ⟨(c.ptr + 1) % W64, (c.left + W32 - 1) % W32,
    (c.count + Fold.weight v.2) % W32, v.1, c.trace ++ [c.ptr]⟩

def loop (body : Fold.Step σ) (mem : Nat → UInt8) :
    Nat → Position σ → Option (Position σ)
  | 0, _ => none
  | fuel+1, c =>
    let d := advancePtr body mem c
    if d.left ≠ 0 then loop body mem fuel d else some d

def run (body : Fold.Step σ) (mem : Nat → UInt8) (p len : Nat)
    (s : σ) : Option (Position σ) :=
  let c : Position σ := ⟨p % W64, len % W32, 0, s, []⟩
  if c.left = 0 then some c else loop body mem c.left c

def project (p n : Nat) (c : Cursor.Cfg σ) : Position σ :=
  ⟨(p + c.i) % W64, n-c.i, c.count, c.st, c.trace⟩

theorem tick (body : Fold.Step σ) (mem : Nat → UInt8) (p n : Nat)
    (c : Cursor.Cfg σ) (hn : n < W32) (fit : p+n ≤ W64)
    (hi : c.i < n) (hc : c.count ≤ c.i) :
    advancePtr body mem (project p n c) = project p n (Cursor.step body mem p c) := by
  have idx := (Cursor.step_facts body mem p n c hn fit hi hc).1
  have addr : (p + c.i) % W64 = p + c.i := Nat.mod_eq_of_lt (by omega)
  have dec : (n - c.i + W32 - 1) % W32 = n - (c.i + 1) := by
    rw [show n - c.i + W32 - 1 = (n - (c.i + 1)) + W32 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [advancePtr, project, idx, addr, dec, Nat.add_assoc]
  simp only [Cursor.step, Cursor.advance, addr]

theorem loops (body : Fold.Step σ) (mem : Nat → UInt8) (p n : Nat)
    (hn : n < W32) (fit : p+n ≤ W64) (fuel : Nat) (c : Cursor.Cfg σ)
    (hi : c.i < n) (hc : c.count ≤ c.i) :
    loop body mem fuel (project p n c) =
      (Cursor.loopL body mem p n fuel c).map (project p n) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ k ih =>
    obtain ⟨idx,bd,_,_⟩ := Cursor.step_facts body mem p n c hn fit hi hc
    simp only [loop, Cursor.loopL, tick body mem p n c hn fit hi hc]
    have branch : (project p n (Cursor.step body mem p c)).left ≠ 0 ↔
        (Cursor.step body mem p c).i < n := by simp only [project]; omega
    simp only [branch]
    split
    next h => exact ih _ h (by omega)
    next => rfl

theorem run_value (body : Fold.Step σ) (mem : Nat → UInt8) (p len : Nat)
    (s : σ) (fit : p + len % W32 ≤ W64) :
    let n := len % W32
    ∃ d, run body mem p len s = some d ∧
      d.ptr = (p+n) % W64 ∧ d.left = 0 ∧ d.count ≤ n ∧
      d.trace = (List.range n).map (fun j => p+j) ∧
      (d.st,d.count) = Fold.run body s (Cursor.slice mem p 0 n) := by
  intro n
  have hn : n < W32 := Nat.mod_lt _ (by decide)
  have eq : run body mem p len s =
      (Cursor.run body mem p len s).map (project p n) := by
    by_cases h : 0 < n
    · have h' := loops body mem p n hn fit n ⟨0,0,s,[]⟩ h (Nat.le_refl _)
      simp only [project, Nat.add_zero, Nat.sub_zero] at h'
      change 0 < len % W32 at h
      simp only [run, Cursor.run, if_pos h, if_neg (Nat.ne_of_gt h)]
      exact h'
    · have z : len % W32 = 0 := Nat.eq_zero_of_not_pos h
      simp [run, Cursor.run, z, project, n]
  obtain ⟨c, ran, idx, bd, tr, out⟩ := Cursor.run_value body mem p len s fit
  refine ⟨project p n c, ?_, ?_, ?_, bd, tr, out⟩
  · rw [eq, ran]; rfl
  · simp only [project, idx, n]
  · simp [project, idx, n]

#print axioms run_value
end Splendida.Countdown
