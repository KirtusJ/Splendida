import Splendida.Slots

namespace Splendida.Scatter

open Splendida.Fold

/-- One-byte reconstruction, restricted to the supplied start. -/
def CutState {S : Type} (rule : Step S) (start : S)
    (seed : UInt8 → S) : Prop :=
  ∀ (xs : List UInt8) (b : UInt8),
    (run rule start (xs ++ [b])).1 = seed b

/-- Only the start and possible seam seeds need to be checked. -/
def SeedClosed {S : Type} (rule : Step S) (start : S)
    (seed : UInt8 → S) : Prop :=
  (∀ b, (rule start b).1 = seed b) ∧
  (∀ a b, (rule (seed a) b).1 = seed b)

theorem cutState_iff_seedClosed {S : Type}
    (rule : Step S) (start : S) (seed : UInt8 → S) :
    CutState rule start seed ↔ SeedClosed rule start seed := by
  constructor
  · intro h
    have first : ∀ b, (rule start b).1 = seed b := by
      intro b
      simpa [run] using h [] b
    refine ⟨first, ?_⟩
    intro a b
    simpa [run, first a] using h [a] b
  · rintro ⟨first, closed⟩
    have aux :
        ∀ (xs : List UInt8) (s : S),
          (∀ a, (rule s a).1 = seed a) →
          ∀ b, (run rule s (xs ++ [b])).1 = seed b := by
      intro xs
      induction xs with
      | nil =>
        intro s hs b
        simpa [run] using hs b
      | cons a xs ih =>
        intro s hs b
        have next : ∀ c, (rule (rule s a).1 c).1 = seed c := by
          rw [hs a]
          exact closed a
        simpa [run] using ih (rule s a).1 next b
    exact fun xs b => aux xs start first b

/-- Replacing the true incoming state at a nonzero cut preserves
    the entire ordered trace. -/
theorem positions_seed_cut {S : Type}
    (rule : Step S) (start : S) (seed : UInt8 → S)
    (h : SeedClosed rule start seed)
    (base : Nat) (xs : List UInt8) (b : UInt8)
    (ys : List UInt8) :
    positions rule start base ((xs ++ [b]) ++ ys) =
      positions rule start base (xs ++ [b]) ++
      positions rule (seed b) (base + (xs ++ [b]).length) ys := by
  have cut := (cutState_iff_seedClosed rule start seed).2 h
  rw [positions_append rule start base (xs ++ [b]) ys, cut xs b]

/-- A worker uses either the initial state or one byte before the cut. -/
def incoming {S : Type} (start : S) (seed : UInt8 → S) (past : List UInt8) : S :=
  match past.getLast? with
  | none => start
  | some b => seed b

theorem incoming_spec {S : Type} (rule : Step S) (start : S) (seed : UInt8 → S)
    (h : SeedClosed rule start seed) (past : List UInt8) :
    incoming start seed past = (run rule start past).1 := by
  rcases List.eq_nil_or_concat past with rfl | ⟨xs, b, rfl⟩
  · rfl
  · rw [List.concat_eq_append, (cutState_iff_seedClosed rule start seed).2 h xs b]
    simp [incoming]

/-- Independent local indices, translated by the number of preceding input
    bytes. Each result is merged in input order, regardless of finish order. -/
def assembled {S : Type} (rule : Step S) (start : S) (seed : UInt8 → S)
    (base : Nat) (past : List UInt8) : List (List UInt8) → List Nat
  | [] => []
  | xs :: rest =>
    (positions rule (incoming start seed past) 0 xs).map
      (fun i => i + (base + past.length)) ++
    assembled rule start seed base (past ++ xs) rest

theorem assembled_spec {S : Type} (rule : Step S) (start : S) (seed : UInt8 → S)
    (h : SeedClosed rule start seed) (base : Nat)
    (past : List UInt8) (chunks : List (List UInt8)) :
    assembled rule start seed base past chunks =
    positions rule (run rule start past).1 (base + past.length) chunks.flatten := by
  induction chunks generalizing past with
  | nil => rfl
  | cons xs rest ih =>
    rw [assembled, incoming_spec rule start seed h past, ih, List.flatten_cons,
      positions_append, run_append rule start past xs, List.length_append,
      ← Nat.add_assoc, ← positions_shift]
    simp

/-- Arbitrary chunk boundaries, including empty chunks. No scheduling or
    machine-level assumption appears in this list identity. -/
theorem merge_correct {S : Type} (rule : Step S) (start : S) (seed : UInt8 → S)
    (h : SeedClosed rule start seed) (base : Nat) (chunks : List (List UInt8)) :
    assembled rule start seed base [] chunks = positions rule start base chunks.flatten := by
  simpa [run] using assembled_spec rule start seed h base [] chunks

theorem omit_count_if_room {S : Type} (rule : Step S) (s : S) (xs : List UInt8)
    (capacity : Nat) (room : xs.length ≤ capacity) :
    (run rule s xs).2 ≤ capacity :=
  Nat.le_trans (count_le_length rule s xs) room

#print axioms cutState_iff_seedClosed
#print axioms merge_correct
#print axioms omit_count_if_room

end Splendida.Scatter
