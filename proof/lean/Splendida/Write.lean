import Splendida.Scatter

namespace Splendida.Scatter

open Splendida.Fold

/-- Sequential writing pass. The cursor is an output-slot index,
    independently of the absolute input index `base`.
    Each emitting step writes exactly one slot before advancing the
    cursor. Non-emitting steps leave both cursor and buffer unchanged. -/
def writePass {S : Type} (rule : Step S) (s : S)
    (base cursor : Nat) (buf : List Nat) : List UInt8 → List Nat
  | [] => buf
  | b :: xs =>
    let p := rule s b
    if p.2 then
      writePass rule p.1 (base + 1) (cursor + 1)
        (buf.set cursor base) xs
    else
      writePass rule p.1 (base + 1) cursor buf xs

/-- A write at the first available slot preserves all preceding
    slots and all slots strictly following the write. -/
theorem set_next_slot (pre : List Nat) (old : Nat)
    (tail : List Nat) (v : Nat) :
    (pre ++ old :: tail).set pre.length v =
      pre ++ v :: tail := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    simp [List.set, ih]

/-- General cursor invariant. `pre` is already committed output;
    `free` is the still-available part of the original buffer.
    The capacity premise ensures that every emitting transition
    has a real slot to replace, rather than relying on the behavior
    of List.set outside the buffer. -/
theorem writePass_refines {S : Type}
    (rule : Step S) (s : S) (base : Nat)
    (pre free : List Nat) (xs : List UInt8)
    (h : (positions rule s base xs).length ≤ free.length) :
    writePass rule s base pre.length (pre ++ free) xs =
      pre ++ (positions rule s base xs ++
        free.drop (positions rule s base xs).length) := by
  induction xs generalizing s base pre free with
  | nil =>
    simp [writePass, positions]
  | cons b xs ih =>
    cases he : (rule s b).2 with
    | false =>
      have fits :
          (positions rule (rule s b).1 (base + 1) xs).length
            ≤ free.length := by
        simpa [positions, he] using h
      simp [writePass, positions, he]
      exact ih (s := (rule s b).1) (base := base + 1)
        (pre := pre) (free := free) fits
    | true =>
      cases free with
      | nil =>
        simp [positions, he] at h
      | cons old tail =>
        have fits :
            (positions rule (rule s b).1 (base + 1) xs).length
              ≤ tail.length := by
          simpa [positions, he] using h
        have step :=
          ih (s := (rule s b).1) (base := base + 1)
            (pre := pre ++ [base]) (free := tail) fits
        simp [writePass, positions, he, set_next_slot]
        simpa [List.append_assoc] using step

/-- At cursor zero the streaming count is the sufficient capacity
    check. The complete result is the ordered event prefix followed
    by the original buffer's untouched remainder. -/
theorem writePass_exact {S : Type}
    (rule : Step S) (s : S) (base : Nat)
    (buf : List Nat) (xs : List UInt8)
    (h : (run rule s xs).2 ≤ buf.length) :
    writePass rule s base 0 buf xs =
      positions rule s base xs ++ buf.drop (run rule s xs).2 := by
  have fits : (positions rule s base xs).length ≤ buf.length := by
    rw [positions_length]
    exact h
  have result :=
    writePass_refines rule s base [] buf xs fits
  simpa [positions_length] using result

/-- Observation lemma for an exact prefix replacement.
    The suffix equality holds at every cut at or beyond the written
    prefix, including the cut immediately after its last slot. -/
theorem replacement_views (vs buf : List Nat)
    (h : vs.length ≤ buf.length) :
    (vs ++ buf.drop vs.length).take vs.length = vs ∧
    (∀ k : Nat, vs.length ≤ k →
      (vs ++ buf.drop vs.length).drop k = buf.drop k) := by
  induction vs generalizing buf with
  | nil =>
    simp
  | cons v vs ih =>
    cases buf with
    | nil =>
      simp at h
    | cons old tail =>
      have fits : vs.length ≤ tail.length := by
        simpa using h
      have rest := ih tail fits
      constructor
      · simp [rest.1]
      · intro k hk
        cases k with
        | zero =>
          simp at hk
        | succ k =>
          have after : vs.length ≤ k := by
            simpa using hk
          simpa using rest.2 k after

/-- Exact observable prefix, every untouched suffix, and unchanged
    total capacity. No assumption about the old slot values. -/
theorem writePass_views {S : Type}
    (rule : Step S) (s : S) (base : Nat)
    (buf : List Nat) (xs : List UInt8)
    (h : (run rule s xs).2 ≤ buf.length) :
    (writePass rule s base 0 buf xs).take (run rule s xs).2 =
      positions rule s base xs ∧
    (∀ k : Nat, (run rule s xs).2 ≤ k →
      (writePass rule s base 0 buf xs).drop k = buf.drop k) ∧
    (writePass rule s base 0 buf xs).length = buf.length := by
  have fits : (positions rule s base xs).length ≤ buf.length := by
    rw [positions_length]
    exact h
  have views := replacement_views (positions rule s base xs) buf fits
  rw [positions_length] at views
  rw [writePass_exact rule s base buf xs h]
  refine ⟨views.1, views.2, ?_⟩
  simp only [List.length_append, List.length_drop, positions_length]
  omega

/-- Logical result of the capacity decision. Both branches expose
    the exact needed length and the resulting buffer. -/
inductive SlotResult where
  | success (needed : Nat) (buffer : List Nat)
  | short (needed : Nat) (buffer : List Nat)

/-- First pass counts without receiving a writable buffer.
    Only the successful branch invokes the sequential writing pass,
    restarting from the original state and input origin. -/
def decideSlots {S : Type} (rule : Step S) (s : S)
    (base : Nat) (buf : List Nat) (xs : List UInt8) : SlotResult :=
  let needed := (run rule s xs).2
  if needed ≤ buf.length then
    .success needed (writePass rule s base 0 buf xs)
  else
    .short needed buf

/-- Success returns the exact event count and exact prefix replacement. -/
theorem decideSlots_success {S : Type}
    (rule : Step S) (s : S) (base : Nat)
    (buf : List Nat) (xs : List UInt8)
    (h : (run rule s xs).2 ≤ buf.length) :
    decideSlots rule s base buf xs =
      .success (positions rule s base xs).length
        (positions rule s base xs ++
          buf.drop (positions rule s base xs).length) := by
  simp only [decideSlots, if_pos h, positions_length]
  rw [writePass_exact rule s base buf xs h]

/-- Failure reports the full required length, not the capacity or
    a truncated count, and returns the original buffer unchanged. -/
theorem decideSlots_short {S : Type}
    (rule : Step S) (s : S) (base : Nat)
    (buf : List Nat) (xs : List UInt8)
    (h : buf.length < (run rule s xs).2) :
    decideSlots rule s base buf xs =
      .short (positions rule s base xs).length buf := by
  simp only [decideSlots, if_neg (Nat.not_le.mpr h), positions_length]

/-- Complete decision refinement stated entirely against the event
    trace specification, with capacity represented by buffer length. -/
theorem decideSlots_refines {S : Type}
    (rule : Step S) (s : S) (base : Nat)
    (buf : List Nat) (xs : List UInt8) :
    decideSlots rule s base buf xs =
      if (positions rule s base xs).length ≤ buf.length then
        .success (positions rule s base xs).length
          (positions rule s base xs ++
            buf.drop (positions rule s base xs).length)
      else
        .short (positions rule s base xs).length buf := by
  by_cases h : (run rule s xs).2 ≤ buf.length
  · have fits : (positions rule s base xs).length ≤ buf.length := by
      rw [positions_length]
      exact h
    rw [if_pos fits]
    exact decideSlots_success rule s base buf xs h
  · have short : ¬ (positions rule s base xs).length ≤ buf.length := by
      rw [positions_length]
      exact h
    rw [if_neg short]
    exact decideSlots_short rule s base buf xs (Nat.lt_of_not_ge h)

end Splendida.Scatter
