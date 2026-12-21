import Splendida.Fold

/-! Inclusive prefix parity for a full-width word, least significant lane first. -/
namespace Splendida.Parity
open Splendida.Fold

def stage (d : Nat) (x : BitVec 64) : BitVec 64 := x ^^^ (x <<< d)

theorem commute (d e : Nat) (x : BitVec 64) :
    stage d (stage e x) = stage e (stage d x) := by
  simp only [stage, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add,
    Nat.add_comm e d, BitVec.xor_assoc]
  rw [← BitVec.xor_assoc (x <<< e), BitVec.xor_comm (x <<< e) (x <<< d), BitVec.xor_assoc]

theorem twice (d : Nat) (x : BitVec 64) :
    stage d (stage d x) = stage (d+d) x := by
  simp only [stage, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add,
    BitVec.xor_assoc]
  rw [← BitVec.xor_assoc (x <<< d)]
  simp

def prefix64 (q : BitVec 64) : BitVec 64 :=
  stage 32 (stage 16 (stage 8 (stage 4 (stage 2 (stage 1 q)))))

/-- The inverse finite difference recovers every input bit. -/
theorem inverse (q : BitVec 64) :
    stage 1 (prefix64 q) = q := by
  unfold prefix64
  rw [commute 1 32, commute 1 16, commute 1 8, commute 1 4, commute 1 2]
  rw [twice, twice 2, twice 4, twice 8, twice 16, twice 32]
  change q ^^^ (q <<< 64) = q
  rw [BitVec.shiftLeft_eq_zero (by decide), BitVec.xor_zero]

theorem zero_bit (q : BitVec 64) :
    (prefix64 q).getLsbD 0 = q.getLsbD 0 := by
  have h := congrArg (fun x : BitVec 64 => x.getLsbD 0) (inverse q)
  simpa [stage] using h

theorem next_bit (q : BitVec 64) (i : Nat) (h : i+1<64) :
    (prefix64 q).getLsbD (i+1) = ((prefix64 q).getLsbD i ^^ q.getLsbD (i+1)) := by
  have eq := congrArg (fun x : BitVec 64 => x.getLsbD (i+1)) (inverse q)
  have inv : ((prefix64 q).getLsbD (i+1) ^^ (prefix64 q).getLsbD i) = q.getLsbD (i+1) := by
    simpa [stage,h] using eq
  rw [← inv]
  generalize (prefix64 q).getLsbD (i+1) = a
  generalize (prefix64 q).getLsbD i = b
  cases a <;> cases b <;> decide

def phases (start : Bool) (q : BitVec 64) : BitVec 64 :=
  prefix64 q ^^^ if start then BitVec.allOnes 64 else 0

def events (p c : BitVec 64) : BitVec 64 := c &&& ~~~p

theorem phase_at_start (s : Bool) (q : BitVec 64) :
    (phases s q).getLsbD 0 = (s ^^ q.getLsbD 0) := by
  unfold phases
  rw [BitVec.getLsbD_xor, zero_bit]
  cases s <;> simp

theorem phase_next (s : Bool) (q : BitVec 64) (i : Nat) (h : i+1<64) :
    (phases s q).getLsbD (i+1) = ((phases s q).getLsbD i ^^ q.getLsbD (i+1)) := by
  have hi : i < 64 := by omega
  unfold phases
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, next_bit _ i h]
  have c (j : Nat) (hj : j < 64) :
      (if s then BitVec.allOnes 64 else 0).getLsbD j = s := by
    cases s <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.getLsbD_allOnes,
      hj,decide_true] <;> simp
  rw [c _ h,c _ hi]
  rw [Bool.xor_assoc, Bool.xor_comm (q.getLsbD (i+1)), Bool.xor_assoc]

/-- Mathematical population count over the first n low bits. -/
def ones (m : BitVec 64) : Nat → Nat
  | 0 => 0
  | n+1 => ones m n + weight (m.getLsbD n)

variable {S : Type} (step : Step S) (ready : Bool → S)

def previous (seed : S) (p : BitVec 64) : Nat → S
  | 0 => seed
  | n+1 => ready (p.getLsbD n)

def summary (seed : S) (start : Bool) (q c : BitVec 64) (n : Nat) : S × Nat :=
  (previous ready seed (phases start q) n, ones (events (phases start q) c) n)

/-- A phase toggle and a candidate event bit. The phase is measured after
    the toggle. A lexical application must justify this choice of phase. -/
def lane (b t e : Bool) : S × Bool :=
  (ready (b ^^ t), e && !(b ^^ t))

/-- A separate first lane handles a carry such as a pending escape.
    Later lanes only need to agree from the two stable states. -/
theorem exact (seed : S) (start : Bool) (xs : List UInt8) (q c : BitVec 64)
    (cap : xs.length ≤ 64)
    (initial : ∀ h : 0 < xs.length,
      step seed xs[0] = lane ready start (q.getLsbD 0) (c.getLsbD 0))
    (later : ∀ i (h : i+1 < xs.length) b,
      step (ready b) xs[i+1] = lane ready b (q.getLsbD (i+1)) (c.getLsbD (i+1))) :
    run step seed xs = summary ready seed start q c xs.length := by
  let p := phases start q
  have link : ∀ i (h : i < xs.length),
      step (previous ready seed p i) xs[i] =
        (ready (p.getLsbD i), (events p c).getLsbD i) := by
    intro i hi
    have top : i < 64 := by omega
    unfold events
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true top, Bool.true_and]
    cases i with
    | zero =>
      unfold p
      rw [previous, initial hi, phase_at_start]
      rfl
    | succ j =>
      rw [previous, later j hi]
      unfold p
      rw [phase_next start q j top]
      rfl
  have upto : ∀ n, n ≤ xs.length →
      run step seed (xs.take n) = summary ready seed start q c n := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ k ih =>
      intro bound
      have hk : k < xs.length := by omega
      rw [List.take_succ_eq_append_getElem hk, run_append, ih (by omega)]
      have applyLane := link k hk
      unfold p at applyLane
      simp only [summary,run,applyLane,Nat.add_zero,ones]
      rfl
  simpa using upto xs.length (Nat.le_refl _)

end Splendida.Parity
