import Splendida.Cursor

/-!
A select query for an implicit event sequence. The algorithm sees only an
address, length, incoming state and a checked range-count operation. The
position list below is a specification. No execution step constructs it.
-/
namespace Splendida.Select
open Cursor
variable {S : Type}

/-- Byte offsets of true transitions in order, relative to the start. -/
def offsets (step : Fold.Step S) (s : S) : List UInt8 → List Nat
  | [] => []
  | b :: bs =>
    let r := step s b
    let tail := (offsets step r.1 bs).map Nat.succ
    if r.2 then 0 :: tail else tail

theorem size (step : Fold.Step S) (s : S) (xs : List UInt8) :
    (offsets step s xs).length = (Fold.run step s xs).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases he : (step s b).2 <;>
      simp [offsets, Fold.run, he, Fold.weight, ih, Nat.add_comm]

theorem split_offsets (step : Fold.Step S) (s : S) (xs ys : List UInt8) :
    offsets step s (xs ++ ys) =
    offsets step s xs ++
      (offsets step (Fold.run step s xs).1 ys).map (fun j => xs.length + j) := by
  induction xs generalizing s with
  | nil => simp [offsets, Fold.run]
  | cons b bs ih =>
    cases he : (step s b).2 <;>
      simp [offsets, Fold.run, he, ih, List.map_map, Function.comp_def, Nat.succ_add]

theorem bound (step : Fold.Step S) (s : S) (xs : List UInt8) (j : Nat)
    (member : j ∈ offsets step s xs) : j < xs.length := by
  induction xs generalizing s j with
  | nil => simp [offsets] at member
  | cons b bs ih =>
    have aux (j : Nat) (h : j ∈ (offsets step (step s b).1 bs).map Nat.succ) :
        j < (b :: bs).length := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (ih _ _ hv)
    cases he : (step s b).2
    · exact aux _ (by simpa [offsets, he] using member)
    · simp only [offsets, he, if_true, List.mem_cons] at member
      rcases member with rfl | hm
      · simp
      · exact aux _ hm

private theorem rebase (mem : Nat → UInt8) (p i j n : Nat) :
    slice mem p (i+j) n = slice mem (p+i) j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [slice, Nat.add_assoc, ih (j+1)]

theorem split_slice (mem : Nat → UInt8) (p a b : Nat) :
    slice mem p 0 (a+b) = slice mem p 0 a ++ slice mem (p+a) 0 b := by
  have aux (i : Nat) :
      slice mem p i (a+b) = slice mem p i a ++ slice mem p (i+a) b := by
    induction a generalizing i with
    | zero => simp [slice]
    | succ a ih => simp [Nat.succ_add, slice, ih, Nat.add_assoc]
  simpa using (aux 0).trans (by rw [← rebase]; simp)

/-- The probe returns state and count or fails. The inputs after the seed
    are the starting address and the exact byte length. -/
abbrev Probe (S : Type) := S → Nat → Nat → Option (S × Nat)

def Exact (step : Fold.Step S) (mem : Nat → UInt8) (probe : Probe S) : Prop :=
  ∀ s ptr n, n < W32 → ptr + n ≤ W64 →
    probe s ptr n = some (Fold.run step s (slice mem ptr 0 n))

structure Answer where
  atByte : Option Nat
  bytes : Nat
  calls : Nat
  deriving Repr

def charge (used base : Nat) (a : Answer) : Answer :=
  ⟨a.atByte.map (fun i => base + i), used + a.bytes, a.calls + 1⟩

/-- An outer none indicates failure. A successful absence is some with
    atByte = none. The fuel counts available probe calls, including the leaf. -/
def search (probe : Probe S) : Nat → S → Nat → Nat → Nat → Option Answer
  | 0, _, _, _, _ => none
  | fuel+1, s, p, n, k =>
    if n ≤ k then some ⟨none,0,0⟩
    else if n = 1 then
      (probe s p 1).map fun r => ⟨if k < r.2 then some 0 else none,1,1⟩
    else
      let m := n/2
      (probe s p m).bind fun r =>
        if k < r.2 then (search probe fuel s p m k).map (charge m 0)
        else (search probe fuel r.1 (p+m) (n-m) (k-r.2)).map (charge m m)

/-- Under an exact probe, the loop returns the requested position or a true
    absence. For n ≤ 2^depth it uses at most depth+1 nonempty probes and
    passes a total length of at most n, including bytes read repeatedly. -/
theorem correct {step : Fold.Step S} {mem : Nat → UInt8} {probe : Probe S}
    (ok : Exact step mem probe)
    (depth : Nat) (s : S) (p n k : Nat) (hn : n < W32) (hp : p+n ≤ W64)
    (cap : n ≤ 2^depth) :
    ∃ a, search probe (depth+1) s p n k = some a ∧
      a.atByte = (offsets step s (slice mem p 0 n))[k]? ∧
      a.bytes ≤ n ∧ a.calls ≤ depth+1 ∧ a.calls ≤ a.bytes := by
  induction depth generalizing s p n k <;> by_cases done : n ≤ k
  all_goals try
    have endPos : (offsets step s (slice mem p 0 n))[k]? = none := by
      apply List.getElem?_eq_none
      rw [size]
      have le := Fold.count_le_length step s (slice mem p 0 n)
      rw [slice_length] at le
      exact Nat.le_trans le done
    simp only [search, if_pos done, endPos]
    exact ⟨_,rfl,rfl,Nat.zero_le _,Nat.zero_le _,Nat.le_refl _⟩
  all_goals by_cases one : n = 1
  all_goals try
    subst n
    have kz : k = 0 := by omega
    subst k
    cases he : (step s (mem p)).2 <;>
      simp [search, ok s p 1 hn hp, slice, Fold.run, offsets, he, Fold.weight]
  · simp at cap; omega
  rename_i depth ih
  rw [Nat.pow_succ] at cap
  let m := n/2
  have left : m < n := by unfold m; omega
  have right : n-m < n := by unfold m; omega
  let xs := slice mem p 0 m
  let ys := slice mem (p+m) 0 (n-m)
  have blocks : slice mem p 0 n = xs ++ ys := by
    have h := split_slice mem p m (n-m)
    rw [Nat.add_sub_of_le (Nat.le_of_lt left)] at h
    exact h
  have mid := ok s p m (by omega) (by omega)
  rw [search, if_neg done, if_neg one]
  unfold m at mid
  simp only [mid, Option.bind, blocks, split_offsets]
  by_cases side : k < (Fold.run step s xs).2
  · obtain ⟨a, aok, pos, used, calls, nz⟩ :=
      ih s p m k (by omega) (by omega) (by unfold m; omega)
    have lt : k < (offsets step s xs).length := by rwa [size]
    refine ⟨charge m 0 a, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [xs, m] at side aok ⊢
      rw [if_pos side, aok]; rfl
    · rw [List.getElem?_append_left lt]
      simp [charge, pos, xs]
    · simp only [charge]; unfold m at *; omega
    · simp only [charge]; omega
    · simp only [charge]; omega
  · obtain ⟨a, aok, pos, used, calls, nz⟩ :=
      ih (Fold.run step s xs).1 (p+m) (n-m) (k-(Fold.run step s xs).2)
        (by omega) (by omega) (by unfold m; omega)
    have ge : (offsets step s xs).length ≤ k := by rw [size]; omega
    refine ⟨charge m m a, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [xs, m] at side aok ⊢
      rw [if_neg side, aok]; rfl
    · rw [List.getElem?_append_right ge, size, List.getElem?_map]
      simp only [charge, pos, xs, ys, slice_length]
    · simp only [charge]; omega
    · simp only [charge]; omega
    · simp only [charge]; omega

/-- The position is the byte at which the prefix count crosses k. -/
theorem crosses (step : Fold.Step S) (s : S) (xs : List UInt8) (k j : Nat) :
    (offsets step s xs)[k]? = some j ↔
      j < xs.length ∧ (Fold.run step s (xs.take j)).2 = k ∧
        (Fold.run step s (xs.take (j+1))).2 = k+1 := by
  induction xs generalizing s k j with
  | nil => simp [offsets]
  | cons x xs ih =>
    have tail (k j : Nat) :
        ((offsets step (step s x).1 xs).map Nat.succ)[k]? = some (j+1) ↔
         (offsets step (step s x).1 xs)[k]? = some j := by
      rw [List.getElem?_map]
      cases (offsets step (step s x).1 xs)[k]? <;> simp
    have positive (k : Nat) :
        ((offsets step (step s x).1 xs).map Nat.succ)[k]? ≠ some 0 := by
      rw [List.getElem?_map]
      cases (offsets step (step s x).1 xs)[k]? <;> simp
    cases j with
    | zero =>
      cases k <;> cases hx : (step s x).2 <;>
        simp [offsets, hx, Fold.run, Fold.weight, positive]
    | succ j =>
      cases k <;> cases hx : (step s x).2 <;>
        simp only [offsets, hx, if_true, Bool.false_eq_true, if_false, List.getElem?_cons_zero,
          List.getElem?_cons_succ, tail, ih, List.length_cons, Nat.succ_lt_succ_iff,
          List.take_succ_cons, Fold.run, Fold.weight] <;>
        simp <;> omega

theorem absent (step : Fold.Step S) (s : S) (xs : List UInt8) (k : Nat) :
    (offsets step s xs)[k]? = none ↔ (Fold.run step s xs).2 ≤ k := by
  rw [List.getElem?_eq_none_iff, size]

#print axioms crosses
#print axioms absent
#print axioms correct
end Splendida.Select
