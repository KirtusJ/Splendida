import Splendida.Representation

/-! Deciding when a fold admits a state-independent sum. Each step emits
at most one event. All input bytes and all seeds are in scope. -/
namespace Splendida.Additive
open Splendida.Fold Splendida.Representation

variable {n : Nat} (t : Step (Fin (n+1)))

/-- Successor plus one radix per event. The zero row forces the only
    possible per-byte contribution. -/
def cell (s : Fin (n+1)) (b : UInt8) : Nat :=
  (t s b).1.val + (n+1) * weight (t s b).2

def localLaw (w : UInt8 → Nat) : Prop :=
  ∀ s b, cell t s b = s.val + w b

def accepts : Bool :=
  every (n+1) fun s => allBytes fun b => decide (cell t s b = s.val + cell t 0 b)

def value (s : Fin (n+1)) (xs : List UInt8) : Nat :=
  (run t s xs).1.val + (n+1) * (run t s xs).2

def exactSum (w : UInt8 → Nat) : Prop :=
  ∀ s xs, value t s xs = s.val + (xs.map w).sum

theorem local_iff (w : UInt8 → Nat) : localLaw t w ↔ exactSum t w := by
  constructor
  · intro h s xs
    induction xs generalizing s with
    | nil => simp [value, run]
    | cons x xs ih =>
      have a := h s x
      have b := ih (t s x).1
      unfold cell at a
      unfold value at b ⊢
      simp only [run, List.map_cons, List.sum_cons, Nat.mul_add]
      omega
  · intro h s b
    simpa [value, cell, run] using h s [b]

theorem unique {w : UInt8 → Nat} (h : exactSum t w) : w = cell t 0 := by
  funext b
  simpa using ((local_iff t w).mpr h 0 b).symm

theorem accepts_iff : accepts t = true ↔ exactSum t (cell t 0) := by
  rw [← local_iff]
  simp only [accepts, every_iff, bytes_iff, decide_eq_true_eq, localLaw]

theorem complete : accepts t = true ↔ ∃ w, exactSum t w := by
  constructor
  · exact fun h => ⟨_, (accepts_iff t).mp h⟩
  · rintro ⟨w, h⟩
    exact (accepts_iff t).mpr (unique t h ▸ h)

/-- Use the highest seed. Even a contribution of one full radix is legal. -/
theorem bound (h : accepts t = true) (x : UInt8) : cell t 0 x ≤ n+1 := by
  have a := (local_iff t _).mpr ((accepts_iff t).mp h) (Fin.last n) x
  unfold cell at a
  rw [Fin.val_last] at a
  have b := Nat.mul_le_mul_left (n+1) (weight_le_one (t (Fin.last n) x).2)
  rw [Nat.mul_one] at b
  unfold cell
  omega

/-- Both observables are recovered, including when the seed is nonzero. -/
theorem recover (h : accepts t = true) (s : Fin (n+1)) (xs : List UInt8) :
    let z := s.val + (xs.map (cell t 0)).sum
    (z % (n+1), z / (n+1)) = ((run t s xs).1.val, (run t s xs).2) := by
  dsimp only
  rw [← (accepts_iff t).mp h s xs]
  unfold value
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (run t s xs).1.isLt,
      Nat.add_mul_div_left _ _ (Nat.succ_pos n),
      Nat.div_eq_of_lt (run t s xs).1.isLt, Nat.zero_add]

theorem width8 (f : Step (Fin 8)) (h : accepts f = true)
    (s : Fin 8) (xs : List UInt8) (hlen : xs.length < 2^32) :
    s.val + (xs.map (cell f 0)).sum < 2^35 ∧ (run f s xs).2 < 2^32 := by
  rw [← (accepts_iff f).mp h s xs]
  unfold value
  have k := count_le_length f s xs
  omega

end Splendida.Additive
