import Splendida.Representation

/-! Preserve the original first byte of each nonempty run of ordinary bytes.
    The observation includes the final state and count for every seed. -/
namespace Splendida.Runs
open Splendida.Fold Splendida.Representation

variable {S : Type} (step : Step S) (marked : UInt8 → Bool)

/-- When fresh, keep the next byte. Inside a run, skip ordinary bytes. -/
def shrink (fresh : Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    let tail := shrink (marked b) bs
    if fresh || marked b then b :: tail else tail

def Quiet (s : S) : Prop :=
  ∀ b, marked b = false → step s b = (s, false)

/-- Neither agreement of first successors nor silence on first entry is needed. -/
def Stable : Prop :=
  ∀ s x, marked x = false → Quiet step marked (step s x).1

def Preserves : Prop :=
  ∀ s xs, run step s (shrink marked true xs) = run step s xs

theorem stable_iff : Stable step marked ↔ Preserves step marked := by
  constructor
  · intro h
    have aux : ∀ xs s fresh, (fresh = false → Quiet step marked s) →
        run step s (shrink marked fresh xs) = run step s xs := by
      intro xs
      induction xs with
      | nil => intros; rfl
      | cons x xs ih =>
        intro s f quiet
        have tail := ih (step s x).1 (marked x) (h s x)
        cases mx : marked x with
        | true =>
          simp only [mx] at tail
          simp [shrink, mx, run, tail]
        | false =>
          simp only [mx] at tail
          cases f with
          | true => simp [shrink, mx, run, tail]
          | false =>
            have stay := quiet rfl x mx
            simp only [stay] at tail
            simp [shrink, mx, run, stay, weight, tail]
    exact fun s xs => aux xs s true (by simp)
  · intro p s x hx y hy
    have eq := p s [x,y]
    simp [shrink, run, hx, hy] at eq
    rcases eq with ⟨state, extra⟩
    have e : (step (step s x).1 y).2 = false := by
      cases flag : (step (step s x).1 y).2 with
      | false => rfl
      | true => simp [flag,weight] at extra
    exact Prod.ext state.symm e

/-- A caller may mix identity and contraction at arbitrary boundaries.
    In particular, an untouched tail is permitted. -/
inductive Segments (classify : UInt8 → Bool) : List UInt8 → List UInt8 → Prop
  | nil : Segments classify [] []
  | add {x y a b} : (y = x ∨ y = shrink classify true x) → Segments classify a b →
      Segments classify (x ++ a) (y ++ b)

theorem segments_sound (h : Stable step marked) {x y}
    (proof : Segments marked x y) (s : S) :
    run step s y = run step s x := by
  induction proof generalizing s with
  | nil => rfl
  | @add x y a b k _ ih =>
    have e : run step s y = run step s x := by
      rcases k with rfl | rfl
      · rfl
      · exact (stable_iff step marked).mp h s x
    rw [run_append,run_append,e,ih]

/-- Finite decidable specification. No enumeration of input blocks. -/
def test {n} (t : Step (Fin n)) (m : UInt8 → Bool) : Bool :=
  every n fun s => allBytes fun x => m x || allBytes fun y =>
    m y || decide (t (t s x).1 y = ((t s x).1, false))

theorem test_iff {n} (t : Step (Fin n)) (m : UInt8 → Bool) :
    test t m = true ↔ Preserves t m := by
  rw [← stable_iff]
  simp only [test, every_iff, bytes_iff, Bool.or_eq_true, decide_eq_true_eq, Stable, Quiet]
  constructor
  · intro h s x hx y hy
    exact ((h s x).resolve_left (by simp [hx]) y).resolve_left (by simp [hy])
  · intro h s x
    by_cases a : m x = true
    · exact Or.inl a
    right
    intro y
    by_cases b : m y = true
    · exact Or.inl b
    exact Or.inr (h s x (by simpa using a) y (by simpa using b))

/-- Equivalent factoring of the check through the image of ordinary
    transitions. An implementation can retain one incoming edge per state. -/
def Reached (v : S) : Prop :=
  ∃ s x, marked x = false ∧ (step s x).1 = v

theorem reached_iff :
    (∀ v, Reached step marked v → Quiet step marked v) ↔ Preserves step marked := by
  rw [← stable_iff]
  constructor
  · exact fun h s x hx => h _ ⟨s,x,hx,rfl⟩
  · rintro h _ ⟨s,x,hx,rfl⟩
    exact h s x hx

/-- Bit i marks byte i. Shifting the word moves the previous bit to i.
    The low bit keeps the first byte even when the previous block ended in
    an ordinary run. No real byte is represented by a padding bit here. -/
def retain (m : BitVec 64) : BitVec 64 := m ||| (m <<< 1) ||| 1#64

theorem first_kept (m : BitVec 64) : (retain m).getLsbD 0 = true := by
  simp [retain]

theorem keep_step (m : BitVec 64) (i : Nat) (h : i+1 < 64) :
    (retain m).getLsbD (i+1) = (m.getLsbD i || m.getLsbD (i+1)) := by
  have h₀ : i < 64 := by omega
  simp [retain,h,h₀,Bool.or_comm]

/-- Apply the selected bits in increasing order to the actual input. -/
def extract (p : Nat → Bool) (i : Nat) : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
      let more := extract p (i+1) bs
      if p i then b :: more else more

theorem exact_mask (m : BitVec 64) (xs : List UInt8) (cap : xs.length ≤ 64)
    (bits : ∀ i (h : i < xs.length), m.getLsbD i = marked xs[i]) :
    extract (retain m).getLsbD 0 xs = shrink marked true xs := by
  have aux : ∀ (ys : List UInt8) (base : Nat) (fresh : Bool),
      base + ys.length ≤ 64 →
      (∀ i (h : i < ys.length), m.getLsbD (base+i) = marked ys[i]) →
      (base = 0 ∧ fresh = true ∨ 0 < base ∧ m.getLsbD (base-1) = fresh) →
      extract (retain m).getLsbD base ys = shrink marked fresh ys := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons x ys ih =>
      intro base fresh bound valid prev
      have flag : m.getLsbD base = marked x := by simpa using valid 0 (by simp)
      have here : (retain m).getLsbD base = (fresh || marked x) := by
        rcases prev with ⟨rfl,rfl⟩ | ⟨p,e⟩
        · simp [first_kept]
        · cases base with
          | zero => omega
          | succ n =>
            simp only [List.length_cons] at bound
            rw [keep_step _ _ (by omega),flag]
            simpa using congrArg (fun t => t || marked x) e
      have rest : extract (retain m).getLsbD (base+1) ys = shrink marked (marked x) ys := by
        apply ih
        · simp only [List.length_cons] at bound
          omega
        · intro i h
          have start := valid (i+1) (by simpa)
          rw [show base+1+i = base+(i+1) by omega]
          simpa using start
        · exact Or.inr ⟨by omega,by simpa using flag⟩
      simp only [extract,shrink,here,rest]
  exact aux xs 0 true (by simpa) (by simpa using bits) (.inl ⟨rfl,rfl⟩)

/-- Compare the images of whole columns, without comparing their values
    pointwise. A first byte can emit and can choose its own destination. -/
def Image (x : UInt8) (v : S) : Prop := ∃ s, (step s x).1 = v
def Silent (x : UInt8) (v : S) : Prop := step v x = (v,false)

def SameClass (root x : UInt8) : Prop :=
  Image step x = Silent step x ∧ Image step x = Image step root

theorem class_necessary (h : Preserves step marked) {root x : UInt8}
    (a : marked root = false) (b : marked x = false) : SameClass step root x := by
  have st := (stable_iff step marked).mpr h
  have pair : ∀ i j, marked i = false → marked j = false →
      ∀ v, Image step i v → Silent step j v := by
    rintro i j hi hj _ ⟨s,rfl⟩
    exact st s i hi j hj
  have back : ∀ j v, Silent step j v → Image step j v := by
    intro j v p
    exact ⟨v, congrArg Prod.fst p⟩
  constructor
  · funext v
    exact propext ⟨pair x x b b v,back x v⟩
  · funext v
    exact propext ⟨fun hv => back root v (pair x root b a v hv),
                   fun hv => back x v (pair root x a b v hv)⟩

theorem class_sufficient (root : UInt8)
    (cover : ∀ x, marked x = false → SameClass step root x) : Preserves step marked := by
  rw [← stable_iff]
  intro s x hx y hy
  have hit : Image step x (step s x).1 := ⟨s,rfl⟩
  rw [(cover x hx).2,← (cover y hy).2,(cover y hy).1] at hit
  exact hit

/-- The list may also repeat bytes to encode weights. For ordinary
    cardinality take each of the 256 byte values once. -/
def cost (m : UInt8 → Bool) : List UInt8 → Nat
  | [] => 0
  | b :: bs => weight (m b) + cost m bs

theorem least (alphabet : List UInt8) (family : UInt8 → UInt8 → Bool)
    (exactClass : ∀ i x, family i x = false ↔ SameClass step i x)
    (chosen : UInt8)
    (pick : ∀ i, cost (family chosen) alphabet ≤ cost (family i) alphabet)
    (h : Preserves step marked) :
    Preserves step (family chosen) ∧ cost (family chosen) alphabet ≤ cost marked alphabet := by
  have smaller : ∀ i, (∀ x, marked x = false → family i x = false) →
      cost (family i) alphabet ≤ cost marked alphabet := by
    intro i sub
    clear pick
    induction alphabet with
    | nil => exact Nat.le_refl _
    | cons b bs ih =>
      have le : weight (family i b) ≤ weight (marked b) := by
        cases p : marked b with
        | false => simp [sub b p]
        | true => cases family i b <;> decide
      exact Nat.add_le_add le ih
  refine ⟨class_sufficient step _ chosen (fun x hx => (exactClass chosen x).mp hx), ?_⟩
  by_cases p : ∃ i, marked i = false
  · obtain ⟨i,hi⟩ := p
    apply Nat.le_trans (pick i)
    exact smaller i (fun x hx => (exactClass i x).mpr (class_necessary step marked h hi hx))
  · exact smaller chosen (fun x hx => False.elim (p ⟨x,hx⟩))

#print axioms class_necessary
#print axioms class_sufficient
#print axioms least
#print axioms reached_iff
#print axioms exact_mask
#print axioms stable_iff
#print axioms segments_sound
#print axioms test_iff
end Splendida.Runs
