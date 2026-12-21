import Splendida.Handoff
/-! First exact landing. This finite model retains duplicate entries.
    The proof relates the list to the set of possible destinations at
    each prefix, so the multiplicities do not affect the verdict. -/

namespace Splendida.Landing
open Splendida.Handoff Splendida.Fold

variable {T : Type} [DecidableEq T]

def single : List T → Option T
  | [] => none
  | y :: ys => if ys.all (fun z => decide (z = y)) then some y else none

theorem single_iff (p : List T) (y : T) :
    single p = some y ↔ Only (fun u => u ∈ p) y := by
  cases p with
  | nil => simp [single,Only]
  | cons u us =>
    simp only [single,Only,List.mem_cons,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro ok
      split at ok
      next h =>
        cases ok
        exact ⟨.inl rfl,fun z hz => hz.elim id (h z)⟩
      next => contradiction
    · rintro ⟨_,h⟩
      have hu := h u (.inl rfl)
      rw [if_pos]
      · rw [hu]
      · intro z hz
        exact (h z (.inr hz)).trans hu.symm

variable (t : Step T)
def advance (p : List T) (x : UInt8) := p.map (fun y => (t y x).1)

/-- Inspect the initial set too: the answer may be available before reading. -/
def first (p : List T) : List UInt8 → Option (Nat × T)
  | [] => (single p).map (fun y => (0,y))
  | x :: xs =>
    match single p with
    | some y => some (0,y)
    | none => (first (advance t p x) xs).map (fun u => (u.1 + 1,u.2))

def reached (p : List T) (xs : List UInt8) (n : Nat) :=
  afterBytes t (fun u => u ∈ p) (xs.take n)

omit [DecidableEq T] in
theorem at_start (p : List T) (xs : List UInt8) :
    reached t p xs 0 = (fun u => u ∈ p) := by
  funext u
  simp only [reached,List.take_zero]
  exact propext (after_nil t _ u)

omit [DecidableEq T] in
theorem next (p : List T) (xs : List UInt8) (x : UInt8) (n : Nat) :
    reached t p (x :: xs) (n+1) = reached t (advance t p x) xs n := by
  funext z
  apply propext
  simp only [reached, List.take_succ_cons, afterBytes, run, advance, List.mem_map]
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨_,⟨y,hy,rfl⟩,h⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
    exact ⟨y,hy,h⟩

/-- A positive report is exact and minimal. A pending report rules out
    every prefix in the supplied bytes, including the empty prefix. -/
def Correct (p : List T) (xs : List UInt8) : Option (Nat × T) → Prop
  | some (n,y) => n ≤ xs.length ∧ Only (reached t p xs n) y ∧
    ∀ m, m < n → ∀ u, ¬ Only (reached t p xs m) u
  | none => ∀ m, m ≤ xs.length → ∀ u, ¬ Only (reached t p xs m) u

theorem correct (p : List T) (xs : List UInt8) :
    Correct t p xs (first t p xs) := by
  induction xs generalizing p with
  | nil =>
    cases hp : single p with
    | none =>
      simp only [first,hp,Option.map_none,Correct,List.length_nil]
      intro n hn u h
      have hn' : n = 0 := by omega
      rw [hn',at_start] at h
      rw [(single_iff p u).2 h] at hp
      contradiction
    | some u =>
      simp only [first,hp,Option.map_some,Correct]
      refine ⟨Nat.zero_le _,?_,by intro m hm; omega⟩
      change Only (reached t p [] 0) u
      rw [at_start]
      exact (single_iff p u).1 hp
  | cons x xs ih =>
    cases hp : single p with
    | some u =>
      simp only [first,hp,Correct,at_start]
      exact ⟨Nat.zero_le _,(single_iff p u).1 hp,by intro m hm; omega⟩
    | none =>
      have empty : ∀ u, ¬ Only (reached t p (x::xs) 0) u := by
        intro u h
        rw [at_start] at h
        rw [(single_iff p u).2 h] at hp
        contradiction
      have h := ih (advance t p x)
      cases out : first t (advance t p x) xs with
      | none =>
        rw [out] at h
        simp only [first,hp,out,Option.map_none,Correct,List.length_cons]
        intro m hm u
        cases m with
        | zero => exact empty u
        | succ k =>
          rw [next]
          exact h k (by omega) u
      | some r =>
        obtain ⟨n,y⟩ := r
        rw [out] at h
        simp only [Correct] at h
        simp only [first,hp,out,Option.map_some,Correct,List.length_cons]
        refine ⟨by omega, ?_, ?_⟩
        · rw [next]
          exact h.2.1
        · intro m hm u
          cases m with
          | zero => exact empty u
          | succ k =>
            rw [next]
            exact h.2.2 k (by omega) u

#print axioms correct
end Splendida.Landing
