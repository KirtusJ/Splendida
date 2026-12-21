import Splendida.Fold
namespace Splendida.Cursor

def W32 : Nat := 4294967296
def W64 : Nat := 18446744073709551616

structure Cfg (σ : Type) where
  i : Nat
  count : Nat
  st : σ
  trace : List Nat   -- effective addresses loaded, oldest first

variable {σ : Type}

/-- inc r9d / add of the 0-or-1 emission, both with concrete 32-bit wrap. -/
def advance (c : Cfg σ) (a : Nat) (r : σ × Bool) : Cfg σ :=
  { i := (c.i + 1) % W32, count := (c.count + Fold.weight r.2) % W32,
    st := r.1, trace := c.trace ++ [a] }

/-- L: load byte [rcx+r9] (64-bit wrap), run abstract body, advance. -/
def step (body : Fold.Step σ) (mem : Nat → UInt8) (p : Nat)
    (c : Cfg σ) : Cfg σ :=
  advance c ((p + c.i) % W64) (body c.st (mem ((p + c.i) % W64)))

/-- Do-while from label L; trailing `cmp; jb L`. -/
def loopL (body : Fold.Step σ) (mem : Nat → UInt8) (p n : Nat) :
    Nat → Cfg σ → Option (Cfg σ)
  | 0, _ => none
  | fuel + 1, c =>
    if (step body mem p c).i < n
    then loopL body mem p n fuel (step body mem p c)
    else some (step body mem p c)

/-- Entry: n := edx, i = count = 0, `cmp; jae finish`. -/
def run (body : Fold.Step σ) (mem : Nat → UInt8) (p rdx : Nat)
    (s0 : σ) : Option (Cfg σ) :=
  if (0 : Nat) < rdx % W32
  then loopL body mem p (rdx % W32) (rdx % W32) ⟨0, 0, s0, []⟩
  else some ⟨0, 0, s0, []⟩

theorem advance_facts (c : Cfg σ) (a : Nat) (r : σ × Bool) (n : Nat)
    (hn : n < W32) (hi : c.i < n) (hc : c.count ≤ c.i) :
    (advance c a r).i = c.i + 1 ∧ (advance c a r).count ≤ c.i + 1 ∧
    c.count ≤ (advance c a r).count ∧
    (advance c a r).trace = c.trace ++ [a] := by
  have hb := Fold.weight_le_one r.2
  have h1 : (c.i + 1) % W32 = c.i + 1 := Nat.mod_eq_of_lt (by omega)
  have h3 : (c.count + Fold.weight r.2) % W32 = c.count + Fold.weight r.2 :=
    Nat.mod_eq_of_lt (by omega)
  refine ⟨h1, ?_, ?_, rfl⟩
  · show (c.count + Fold.weight r.2) % W32 ≤ c.i + 1
    rw [h3]; omega
  · show c.count ≤ (c.count + Fold.weight r.2) % W32
    rw [h3]; omega

theorem step_facts (body : Fold.Step σ) (mem : Nat → UInt8)
    (p n : Nat) (c : Cfg σ) (hn : n < W32) (hfit : p + n ≤ W64)
    (hi : c.i < n) (hc : c.count ≤ c.i) :
    (step body mem p c).i = c.i + 1 ∧
    (step body mem p c).count ≤ c.i + 1 ∧
    c.count ≤ (step body mem p c).count ∧
    (step body mem p c).trace = c.trace ++ [p + c.i] := by
  have ha : (p + c.i) % W64 = p + c.i := Nat.mod_eq_of_lt (by omega)
  have h := advance_facts c ((p + c.i) % W64)
    (body c.st (mem ((p + c.i) % W64))) n hn hi hc
  have hs : step body mem p c =
      advance c ((p + c.i) % W64) (body c.st (mem ((p + c.i) % W64))) := rfl
  rw [hs]
  rw [ha] at h ⊢
  exact h

theorem loopL_spec (body : Fold.Step σ) (mem : Nat → UInt8)
    (p n : Nat) (hn : n < W32) (hfit : p + n ≤ W64) :
    ∀ (fuel : Nat) (c : Cfg σ), fuel + c.i = n → c.i < n →
      c.count ≤ c.i →
      c.trace = (List.range c.i).map (fun j => p + j) →
      ∃ c', loopL body mem p n fuel c = some c' ∧ c'.i = n ∧
        c'.count ≤ n ∧
        c'.trace = (List.range n).map (fun j => p + j) := by
  intro fuel
  induction fuel with
  | zero => intro c hf hi _ _; exfalso; omega
  | succ k ih =>
    intro c hf hi hc ht
    obtain ⟨e1, e2, _, e4⟩ := step_facts body mem p n c hn hfit hi hc
    have ht' : (step body mem p c).trace =
        (List.range (step body mem p c).i).map (fun j => p + j) := by
      rw [e4, e1, ht]; simp [List.range_succ]
    by_cases hlt : (step body mem p c).i < n
    · obtain ⟨c', r1, r2⟩ :=
        ih (step body mem p c) (by omega) hlt (by omega) ht'
      refine ⟨c', ?_, r2⟩
      rw [loopL, if_pos hlt]; exact r1
    · have hin : (step body mem p c).i = n := by omega
      refine ⟨step body mem p c, ?_, hin, by omega, ?_⟩
      · rw [loopL, if_neg hlt]
      · rw [ht', hin]

theorem run_spec (body : Fold.Step σ) (mem : Nat → UInt8)
    (p rdx : Nat) (s0 : σ) (hfit : p + rdx % W32 ≤ W64) :
    ∃ c, run body mem p rdx s0 = some c ∧ c.i = rdx % W32 ∧
      c.count ≤ rdx % W32 ∧
      c.trace = (List.range (rdx % W32)).map (fun j => p + j) := by
  have hn : rdx % W32 < W32 := Nat.mod_lt _ (by unfold W32; omega)
  by_cases h0 : 0 < rdx % W32
  · obtain ⟨c, r1, r2⟩ := loopL_spec body mem p (rdx % W32) hn hfit
      (rdx % W32) ⟨0, 0, s0, []⟩ rfl h0 (Nat.le_refl 0) rfl
    refine ⟨c, ?_, r2⟩
    show (if (0 : Nat) < rdx % W32 then _ else _) = some c
    rw [if_pos h0]; exact r1
  · have hz : rdx % W32 = 0 := by omega
    refine ⟨⟨0, 0, s0, []⟩, ?_, hz.symm, Nat.zero_le _, by simp [hz]⟩
    show (if (0 : Nat) < rdx % W32 then _ else _) = some _
    rw [if_neg h0]

/-- finish: state byte in bits 32..39, count in low 32, rest zero. -/
theorem pack_facts (s count : Nat) (hs : s < 256)
    (hc : count < 4294967296) :
    (s * 4294967296 + count) % 18446744073709551616 % 4294967296 = count ∧
    (s * 4294967296 + count) % 18446744073709551616 / 4294967296 % 256 = s ∧
    (s * 4294967296 + count) % 18446744073709551616 < 1099511627776 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Exactly the bytes covered by the receiver's data slice, in index order. -/
def slice (mem : Nat → UInt8) (p : Nat) : Nat → Nat → List UInt8
  | _, 0 => []
  | i, n+1 => mem (p+i) :: slice mem p (i+1) n

theorem slice_length (mem : Nat → UInt8) (p i n : Nat) :
    (slice mem p i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [slice, ih]

/-- One modeled instruction group implements the mathematical step without
    an index, data-address or event-counter wrap. -/
theorem step_value (body : Fold.Step σ) (mem : Nat → UInt8)
    (p n : Nat) (c : Cfg σ) (hn : n < W32) (hfit : p + n ≤ W64)
    (hi : c.i < n) (hc : c.count ≤ c.i) :
    let out := body c.st (mem (p+c.i))
    (step body mem p c).st = out.1 ∧
    (step body mem p c).count = c.count + Fold.weight out.2 := by
  have a : (p+c.i) % W64 = p+c.i := Nat.mod_eq_of_lt (by omega)
  simp only [step, advance, a, true_and]
  have b := Fold.weight_le_one (body c.st (mem (p+c.i))).2
  exact Nat.mod_eq_of_lt (by omega)

theorem loop_value (body : Fold.Step σ) (mem : Nat → UInt8)
    (p n : Nat) (hn : n < W32) (hfit : p + n ≤ W64) :
    ∀ (fuel : Nat) (c d : Cfg σ), fuel + c.i = n → c.i < n →
      c.count ≤ c.i → loopL body mem p n fuel c = some d →
      let out := Fold.run body c.st (slice mem p c.i fuel)
      d.st = out.1 ∧ d.count = c.count + out.2 := by
  intro fuel
  induction fuel with
  | zero => intro c d hf hi; omega
  | succ k ih =>
    intro c d hf hi hc result
    have ⟨idx, bound, _⟩ := step_facts body mem p n c hn hfit hi hc
    have ⟨st, count⟩ := step_value body mem p n c hn hfit hi hc
    simp only [loopL] at result
    simp only [slice, Fold.run]
    split at result
    next lt =>
      have r := ih (step body mem p c) d (by omega) lt (by omega) result
      simp only [idx, st, count, Nat.add_assoc] at r
      exact r
    next ge =>
      have zero : k = 0 := by omega
      subst k
      cases result
      simp only [slice,Fold.run,Nat.add_zero]
      exact ⟨st,count⟩

/-- Combine exact traversal, memory order and functional fold for the same run. -/
theorem run_value (body : Fold.Step σ) (mem : Nat → UInt8)
    (p rdx : Nat) (s : σ) (hfit : p + rdx % W32 ≤ W64) :
    let n := rdx % W32
    ∃ d, run body mem p rdx s = some d ∧ d.i = n ∧ d.count ≤ n ∧
      d.trace = (List.range n).map (fun j => p+j) ∧
      (d.st,d.count) = Fold.run body s (slice mem p 0 n) := by
  obtain ⟨d,runD,idx,bd,trace⟩ := run_spec body mem p rdx s hfit
  refine ⟨d,runD,idx,bd,trace,?_⟩
  unfold run at runD
  split at runD
  next pos =>
    have hn := Nat.mod_lt rdx (show 0 < W32 by decide)
    have r := loop_value body mem p _ hn hfit _ ⟨0,0,s,[]⟩ d rfl pos (Nat.le_refl _) runD
    exact Prod.ext r.1 (by simpa using r.2)
  next neg =>
    have empty : rdx % W32 = 0 := by omega
    cases runD
    simp [empty,slice,Fold.run]

#print axioms run_value
#print axioms run_spec
#print axioms pack_facts
end Splendida.Cursor
