import Std

/-! A state lower bound for deterministic acceptance of complete ordinary frames.
    Input symbols are bytes. The empty list is a complete sequence. -/
namespace OrdinaryFrames

abbrev Byte := Fin 256

/-- Read a fresh rack. A non-strike must be followed by exactly one legal
    roll against the remaining rack before a new frame can start. -/
def complete : List Byte → Bool
  | [] => true
  | b :: tail =>
    if b.val / 16 ≠ 10 ∨ b.val % 16 > 10 then false
    else if b.val % 16 = 10 then complete tail
    else match tail with
      | [] => false
      | c :: rest =>
        if c.val / 16 = 10 - b.val % 16 ∧ c.val % 16 ≤ c.val / 16
        then complete rest else false

/-- At a frame boundary an invalid first byte rejects every continuation. -/
theorem bad_first (b : Byte) (bad : b.val / 16 ≠ 10 ∨ b.val % 16 > 10)
    (tail : List Byte) : complete (b :: tail) = false := by
  cases tail <;> simp only [complete, if_pos bad]

/-- A wrong rack or excessive second count also rejects every continuation. -/
theorem bad_second (b c : Byte) (rack : b.val / 16 = 10) (pins : b.val % 16 < 10)
    (bad : ¬(c.val / 16 = 10 - b.val % 16 ∧ c.val % 16 ≤ c.val / 16))
    (tail : List Byte) : complete (b :: c :: tail) = false := by
  have valid : ¬(b.val / 16 ≠ 10 ∨ b.val % 16 > 10) := by omega
  have openFrame : b.val % 16 ≠ 10 := by omega
  simp only [complete, if_neg valid, if_neg openFrame, if_neg bad]

example : complete [] = true := by decide
example : complete [0xaa, 0xa4, 0x66, 0xa0, 0xa0] = true := by decide
example : complete [0xaa, 0xa4] = false := by decide
example : complete [0xa4, 0x67, 0xaa] = false := by decide
example : complete [0xa4, 0x50, 0xaa] = false := by decide

/-- Label 0 is the empty prefix, 1 through 10 name the remaining rack,
    and 11 is the malformed first byte 0x90. -/
def witness (i : Fin 12) : List Byte :=
  if i.val = 0 then [] else if i.val = 11 then [0x90]
  else [⟨0xa0 + (10 - i.val), by omega⟩]

/-- Probe 0 is empty. Probe r in 1 through 10 is the byte (r, 0). -/
def probe (i : Fin 12) : List Byte :=
  if i.val = 0 then [] else [⟨16 * i.val, by omega⟩]

set_option maxHeartbeats 1000000 in
/-- An independent check of all 11 × 12 entries of the separation table.
    Column 11 rejects every probe. Each other column accepts its own. -/
theorem table : ∀ i j : Fin 12, i.val < 11 →
    complete (witness j ++ probe i) = decide (i = j) := by decide

theorem separated (i j : Fin 12) (lt : i < j) :
    complete (witness i ++ probe i) ≠ complete (witness j ++ probe i) := by
  have hi : i.val < 11 := by omega
  rw [table i i hi, table i j hi, decide_eq_true (rfl : i = i),
      decide_eq_false (show i ≠ j by omega)]
  decide

/-- The malformed first byte cannot be repaired by any continuation. -/
theorem permanent (suffix : List Byte) : complete (0x90 :: suffix) = false := by
  exact bad_first _ (by decide) suffix

variable {S : Type}

/-- A total deterministic recognizer, with no representation assumption on states. -/
structure Recognizer (S : Type) where
  initial : S
  step : S → Byte → S
  accept : S → Bool

def reached (m : Recognizer S) (w : List Byte) : S := w.foldl m.step m.initial

def Correct (m : Recognizer S) : Prop :=
  ∀ w, m.accept (reached m w) = complete w

theorem suffix_congruence (m : Recognizer S) (ok : Correct m)
    {u v : List Byte} (eq : reached m u = reached m v) (w : List Byte) :
    complete (u ++ w) = complete (v ++ w) := by
  rw [← ok, ← ok]
  unfold reached at *
  rw [List.foldl_append, List.foldl_append, eq]

/-- The twelve selected words reach pairwise distinct states. -/
theorem twelve_reachable (m : Recognizer S) (ok : Correct m) (i j : Fin 12)
    (eq : reached m (witness i) = reached m (witness j)) : i = j := by
  by_cases h : i < j
  · exact False.elim (separated i j h (suffix_congruence m ok eq (probe i)))
  by_cases k : j < i
  · exact False.elim (separated j i k (suffix_congruence m ok eq.symm (probe j)))
  omega

/-- Delete one image point from an injection and reindex its complement. -/
private theorem injection_size {n k : Nat} (f : Fin n → Fin k)
    (unique : ∀ i j, f i = f j → i = j) : n ≤ k := by
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => exact Fin.elim0 (f 0)
    | succ k =>
      have avoid (i : Fin n) : f i.succ ≠ f 0 := by
        intro h
        exact Fin.succ_ne_zero i (unique _ _ h)
      let g (i : Fin n) : Fin k :=
        ⟨if (f i.succ).val = k then (f 0).val else (f i.succ).val, by
          have := avoid i
          split <;> omega⟩
      apply Nat.succ_le_succ
      apply ih g
      intro i j h
      have same : f i.succ = f j.succ := by
        have e := congrArg Fin.val h
        change (if (f i.succ).val = k then (f 0).val else (f i.succ).val) =
          (if (f j.succ).val = k then (f 0).val else (f j.succ).val) at e
        have := avoid i
        have := avoid j
        split at e <;> split at e <;> omega
      exact Fin.succ_inj.mp (unique _ _ same)

theorem lower_bound {k : Nat} (m : Recognizer (Fin k)) (ok : Correct m) :
    12 ≤ k :=
  injection_size (fun i => reached m (witness i)) (twelve_reachable m ok)

#check twelve_reachable
#check lower_bound
#print axioms bad_first
#print axioms bad_second
#print axioms table
#print axioms separated
#print axioms permanent
#print axioms twelve_reachable
#print axioms lower_bound

end OrdinaryFrames
