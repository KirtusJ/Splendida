/-! Exact equality flags for eight bytes in one word, least significant byte first. -/
namespace Splendida.Octet

def low : BitVec 64 := 0x7f7f7f7f7f7f7f7f

def zeros (x : BitVec 64) : BitVec 64 :=
  ~~~(((x &&& low) + low) ||| x ||| low)

def lane (x : BitVec 64) (i : Nat) : BitVec 8 :=
  x.extractLsb' (8 * i) 8

private theorem low_at (i j : Nat) (hi : i < 8) (hj : j < 8) :
    low.getLsbD (8 * i + j) = decide (j < 7) := by
  have h : ∀ k : Fin 8, (0x7f#8).getLsbD k.val = decide (k.val < 7) := by decide
  rw [show low = (0x7f#8).replicate 8 by decide, BitVec.getLsbD_replicate,
      show (8 * i + j) % 8 = j by omega,
      show decide (8 * i + j < 8 * 8) = true by simp [show 8 * i + j < 64 by omega]]
  exact h ⟨j, hj⟩

/-- Both summands have a zero in the high bit. No carry crosses a byte boundary. -/
theorem boundary (x : BitVec 64) (i : Nat) (hi : i ≤ 8) :
    BitVec.carry (8 * i) (x &&& low) low false = false := by
  cases i with
  | zero => simp
  | succ i =>
    rw [show 8 * (i + 1) = 8 * i + 7 + 1 by omega, BitVec.carry_succ,
        BitVec.getLsbD_and, low_at i 7 (by omega) (by decide)]
    simp [Bool.atLeastTwo]

private theorem carry_off (x : BitVec 64) (i : Nat) (hi : i < 8) (k : Nat) (hk : k ≤ 7) :
    BitVec.carry (8 * i + k) (x &&& low) low false = false ↔
    ∀ j < k, x.getLsbD (8 * i + j) = false := by
  induction k with
  | zero => simp [boundary x i (by omega)]
  | succ k ih =>
    have active : low.getLsbD (8 * i + k) = true := by
      rw [low_at i k hi (by omega), decide_eq_true_eq]
      omega
    have step (a c : Bool) :
        Bool.atLeastTwo a true c = false ↔ c = false ∧ a = false := by
      cases a <;> cases c <;> decide
    rw [← Nat.add_assoc, BitVec.carry_succ, BitVec.getLsbD_and, active, Bool.and_true,
        step, ih (by omega), Nat.forall_lt_succ_right]

theorem zero_iff (x : BitVec 64) (i : Nat) (hi : i < 8) :
    (zeros x).getLsbD (8 * i + 7) = true ↔ lane x i = 0#8 := by
  have high : low.getLsbD (8 * i + 7) = false := low_at i 7 hi (by decide)
  have bound : 8 * i + 7 < 64 := by omega
  have all : lane x i = 0#8 ↔ ∀ j < 8, x.getLsbD (8 * i + j) = false := by
    simp only [lane, BitVec.eq_of_getElem_eq_iff, BitVec.getElem_extractLsb', BitVec.getElem_zero]
  rw [all, Nat.forall_lt_succ_right, ← carry_off x i hi 7 (by decide)]
  simp only [zeros, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_add bound,
    BitVec.getLsbD_and, high, bound]
  simp

theorem low_clear (x : BitVec 64) (i j : Nat) (hi : i < 8) (hj : j < 7) :
    (zeros x).getLsbD (8 * i + j) = false := by
  rw [zeros, BitVec.getLsbD_not, BitVec.getLsbD_or, low_at i j hi (by omega)]
  simp [hj]

def mark (x : BitVec 64) (b : UInt8) : BitVec 64 :=
  zeros (x ^^^ b.toBitVec.replicate 8)

private theorem lane_repeat (b : BitVec 8) (i : Nat) (hi : i < 8) :
    lane (b.replicate 8) i = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_replicate,
      show (8 * i + j) % 8 = j by omega]
  simp [hj, show 8 * i + j < 64 by omega]

/-- Every high bit is exact, even next to adjacent matches. -/
theorem mark_iff (x : BitVec 64) (b : UInt8) (i : Nat) (hi : i < 8) :
    (mark x b).getLsbD (8 * i + 7) = true ↔ lane x i = b.toBitVec := by
  rw [mark, zero_iff _ i hi, lane, BitVec.extractLsb'_xor, BitVec.xor_eq_zero_iff]
  change (lane x i = lane (b.toBitVec.replicate 8) i ↔ lane x i = b.toBitVec)
  rw [lane_repeat _ i hi]

/-- Little-endian packing of independent bytes. -/
def pack : (n : Nat) → (Fin n → UInt8) → BitVec (8 * n)
  | 0, _ => 0
  | n+1, bs => pack n (fun i => bs i.succ) ++ (bs 0).toBitVec

private theorem pack_bit (n : Nat) (bs : Fin n → UInt8) (i : Fin n)
    (j : Nat) (hj : j < 8) :
    (pack n bs).getLsbD (8 * i.val + j) = (bs i).toBitVec.getLsbD j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [pack, BitVec.getLsbD_append, hj]
    | succ i =>
      rw [pack, BitVec.getLsbD_append, Fin.val_succ, if_neg (by omega),
          show 8 * (i.val + 1) + j - 8 = 8 * i.val + j by omega]
      exact ih (fun k => bs k.succ) i

theorem lane_pack (bs : Fin 8 → UInt8) (i : Fin 8) :
    lane (pack 8 bs) i.val = (bs i).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [lane, BitVec.getLsbD_extractLsb', pack_bit _ bs i j hj]
  simp [hj]

theorem packed_iff (bs : Fin 8 → UInt8) (b : UInt8) (i : Fin 8) :
    (mark (pack 8 bs) b).getLsbD (8 * i.val + 7) = true ↔ bs i = b := by
  rw [mark_iff _ _ _ i.isLt, lane_pack, UInt8.toBitVec_inj]

def gather (t : BitVec 64) : BitVec 64 :=
  ((t >>> (7 : Nat)) * 0x0102040810204080) >>> (56 : Nat)

private def expand (x : BitVec 8) : BitVec 64 :=
  pack 8 fun i => if x.getLsbD i.val then 128 else 0

-- Only 256 high-bit patterns remain after low_clear. Check the multiplier
-- on exactly those patterns, then recover arbitrary masks by extensionality.
set_option maxRecDepth 4096 in
private theorem table : ∀ n : Fin 256,
    gather (expand (BitVec.ofFin (w := 8) n)) = (BitVec.ofFin (w := 8) n).setWidth 64 := by decide

private def collect : (n : Nat) → (Fin n → Bool) → BitVec n
  | 0, _ => 0
  | n+1, f => collect n (fun i => f i.succ) ++ BitVec.ofBool (f 0)

private theorem collect_at (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    (collect n f).getLsbD i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [collect, BitVec.getLsbD_append, if_pos (by simp), BitVec.getLsbD_ofBool]
      simp
    | succ i =>
      rw [collect, BitVec.getLsbD_append, Fin.val_succ, if_neg (by omega), Nat.add_sub_cancel]
      exact ih (fun k => f k.succ) i

def Clear (t : BitVec 64) : Prop :=
  ∀ i j : Nat, i < 8 → j < 7 → t.getLsbD (8 * i + j) = false

private theorem recover (t : BitVec 64) (ok : Clear t) (v : BitVec 8)
    (same : ∀ i : Fin 8, v.getLsbD i.val = t.getLsbD (8 * i.val + 7)) :
    t = expand v := by
  have line (i : Fin 8) (j : Nat) (hj : j < 8) :
      t.getLsbD (8 * i.val + j) = (expand v).getLsbD (8 * i.val + j) := by
    rw [expand, pack_bit 8 _ i j hj]
    by_cases h : j = 7
    · subst j
      rw [← same i]
      cases v.getLsbD i.val <;> decide
    · rw [ok _ _ i.isLt (by omega)]
      have h0 : ∀ b : Bool, ∀ k : Fin 7,
          ((if b then 128 else 0) : UInt8).toBitVec.getLsbD k.val = false := by decide
      exact (h0 (v.getLsbD i.val) ⟨j, by omega⟩).symm
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h := line ⟨k / 8, by omega⟩ (k % 8) (by omega)
  simpa [Nat.div_add_mod] using h

theorem gather_at (t : BitVec 64) (ok : Clear t) (i : Fin 8) :
    (gather t).getLsbD i.val = t.getLsbD (8 * i.val + 7) := by
  let v := collect 8 (fun j => t.getLsbD (8 * j.val + 7))
  have same (j : Fin 8) : v.getLsbD j.val = t.getLsbD (8 * j.val + 7) :=
    collect_at 8 _ j
  have eq : gather t = v.setWidth 64 :=
    (congrArg gather (recover t ok v same)).trans (table v.toFin)
  rw [eq, BitVec.getLsbD_setWidth, same i]
  simp [show i.val < 64 by omega]

theorem triplet_iff (bs : Fin 8 → UInt8) (a b c : UInt8) (i : Fin 8) :
    (gather (mark (pack 8 bs) a ||| mark (pack 8 bs) b ||| mark (pack 8 bs) c)).getLsbD i.val
      = true ↔ (bs i = a ∨ bs i = b) ∨ bs i = c := by
  have ok : Clear (mark (pack 8 bs) a ||| mark (pack 8 bs) b ||| mark (pack 8 bs) c) := by
    intro r j hr hj
    simp only [BitVec.getLsbD_or, mark, low_clear _ r j hr hj, Bool.or_false]
  rw [gather_at _ ok i]
  simp only [BitVec.getLsbD_or, Bool.or_eq_true, packed_iff]

#print axioms boundary
#print axioms zero_iff
#print axioms low_clear
#print axioms mark_iff
#print axioms packed_iff
#print axioms gather_at
#print axioms triplet_iff
end Splendida.Octet
