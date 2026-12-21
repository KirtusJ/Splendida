import Splendida.Write

namespace Splendida.Scatter

open Splendida.Fold

/-- Every emitted input index belongs to the half-open input interval.
    This is an input bound, not an output-capacity bound. -/
theorem positions_mem_bounds {S : Type}
    (rule : Step S) (s : S) (origin : Nat) (xs : List UInt8)
    (i : Nat) (hi : i ∈ positions rule s origin xs) :
    origin ≤ i ∧ i < origin + xs.length := by
  induction xs generalizing s origin with
  | nil =>
    simp [positions] at hi
  | cons b xs ih =>
    cases he : (rule s b).2 with
    | false =>
      simp [positions, he] at hi
      have h := ih (rule s b).1 (origin + 1) hi
      simp only [List.length_cons]
      omega
    | true =>
      simp [positions, he] at hi
      simp only [List.length_cons]
      rcases hi with h | h
      · omega
      · have ht := ih (rule s b).1 (origin + 1) h
        omega

/-- Encounter order is strictly increasing: no duplicates and no
    permutation of distinct events can satisfy this same ordering. -/
theorem positions_strict {S : Type}
    (rule : Step S) (s : S) (origin : Nat) (xs : List UInt8) :
    (positions rule s origin xs).Pairwise
      (fun i j => i < j) := by
  induction xs generalizing s origin with
  | nil =>
    simp [positions]
  | cons b xs ih =>
    cases he : (rule s b).2 with
    | false =>
      simp [positions, he]
      exact ih (rule s b).1 (origin + 1)
    | true =>
      have ht := ih (rule s b).1 (origin + 1)
      have hb :
          ∀ j ∈ positions rule (rule s b).1 (origin + 1) xs,
            origin < j := by
        intro j hj
        have h := positions_mem_bounds rule (rule s b).1
          (origin + 1) xs j hj
        omega
      simpa [positions, he, List.pairwise_cons] using
        (And.intro hb ht)

/-- The output cursor immediately before an emitting step is the
    initial cursor plus the count of the preceding INPUT prefix.
    Total fit implies strict slot availability, even when the final
    cursor will equal capacity. -/
theorem emitting_prefix_slot {S : Type}
    (rule : Step S) (s : S) (origin cursor capacity : Nat)
    (pre : List UInt8) (b : UInt8) (post : List UInt8)
    (emit : (rule (run rule s pre).1 b).2 = true)
    (fit : cursor + (run rule s (pre ++ b :: post)).2 ≤ capacity) :
    cursor + (run rule s pre).2 < capacity := by
  rw [← positions_length rule s origin (pre ++ b :: post),
      positions_append, List.length_append] at fit
  rw [← positions_length rule s origin pre]
  simp [positions, emit] at fit
  omega

/-- Mathematical writer with the additional EW01 capacity guard.
    The guard controls the store only. An emitting step advances the
    cursor even if the store is suppressed, matching the unconditional
    original ADD after the guarded store sequence. -/
def guardedWritePass {S : Type} (rule : Step S) (s : S)
    (base cursor capacity : Nat) (buf : List Nat) :
    List UInt8 → List Nat
  | [] => buf
  | b :: xs =>
    let p := rule s b
    if p.2 then
      let nextBuf :=
        if cursor < capacity then buf.set cursor base else buf
      guardedWritePass rule p.1 (base + 1) (cursor + 1)
        capacity nextBuf xs
    else
      guardedWritePass rule p.1 (base + 1) cursor
        capacity buf xs

/-- Under total fit the capacity guard cannot change any store.
    The induction maintains fit for the remaining input at the
    advanced cursor, not merely a bound on the original count. -/
theorem guardedWritePass_eq_of_trace_fit {S : Type}
    (rule : Step S) (s : S)
    (base cursor capacity : Nat) (buf : List Nat)
    (xs : List UInt8)
    (fit :
      cursor + (positions rule s base xs).length ≤ capacity) :
    guardedWritePass rule s base cursor capacity buf xs =
      writePass rule s base cursor buf xs := by
  induction xs generalizing s base cursor buf with
  | nil =>
    rfl
  | cons b xs ih =>
    cases he : (rule s b).2 with
    | false =>
      simp [positions, he] at fit
      simpa [guardedWritePass, writePass, he] using
        (ih (rule s b).1 (base + 1) cursor buf fit)
    | true =>
      simp [positions, he] at fit
      have slot : cursor < capacity := by
        omega
      have restFit :
          cursor + 1 +
            (positions rule (rule s b).1 (base + 1) xs).length
              ≤ capacity := by
        omega
      simpa [guardedWritePass, writePass, he, slot] using
        (ih (rule s b).1 (base + 1) (cursor + 1)
          (buf.set cursor base) restFit)

/-- Count-pass interface: the preflight count suffices to discharge
    every guard in the mathematical writing pass with the same rule,
    initial state, and input. -/
theorem guardedWritePass_eq_of_count_fit {S : Type}
    (rule : Step S) (s : S)
    (base cursor capacity : Nat) (buf : List Nat)
    (xs : List UInt8)
    (fit : cursor + (run rule s xs).2 ≤ capacity) :
    guardedWritePass rule s base cursor capacity buf xs =
      writePass rule s base cursor buf xs := by
  apply guardedWritePass_eq_of_trace_fit
  rw [positions_length]
  exact fit

/-- EW01 starts the writing pass at output slot zero. -/
theorem guardedWritePass_eq_preflight {S : Type}
    (rule : Step S) (s : S)
    (base capacity : Nat) (buf : List Nat)
    (xs : List UInt8)
    (fit : (run rule s xs).2 ≤ capacity) :
    guardedWritePass rule s base 0 capacity buf xs =
      writePass rule s base 0 buf xs := by
  apply guardedWritePass_eq_of_count_fit
  simpa using fit

/-- A valid u32 input length suffices for every zero-origin emitted
    index to be representable as a u32. -/
theorem positions_mem_u32 {S : Type}
    (rule : Step S) (s : S) (xs : List UInt8)
    (n32 : xs.length < 2 ^ 32)
    (i : Nat) (hi : i ∈ positions rule s 0 xs) :
    i < 2 ^ 32 := by
  have h := positions_mem_bounds rule s 0 xs i hi
  omega

/-- The four bytes of a valid u32 output slot fit inside the
    mathematical byte extent, and that exclusive extent is below
    2^34 for a u32 capacity. No pointer-base claim is made. -/
theorem slot_byte_extent
    (slot capacity : Nat)
    (valid : slot < capacity)
    (cap32 : capacity < 2 ^ 32) :
    4 * slot + 4 ≤ 4 * capacity ∧
      4 * capacity < 2 ^ 34 := by
  omega

end Splendida.Scatter
