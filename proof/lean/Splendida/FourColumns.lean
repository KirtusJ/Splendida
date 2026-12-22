import Splendida.RegisterImage

/-! A four-state, four-column decision with an absorbing fifth state.
    This is an argument about ER01 rules. The two immediate words have
    explicit layout obligations. Parsing the image and matching the source
    FT01 table to this family are separate receiver checks. -/
namespace Splendida.FourColumns
open RegisterImage RegisterRule

abbrev Cells := Fin 4 → Fin 4 → Fin 5

def source (c : Cells) : Fold.Step (Fin 5) := fun q x =>
  if h : q.val < 4 then
    if k : x.toNat < 4 then
      let d := c ⟨q.val,h⟩ ⟨x.toNat,k⟩
      (d, decide (d = 4))
    else (4,true)
  else (4,false)

def encode (q : Fin 5) : UInt8 := if q = 4 then 255 else UInt8.ofNat q.val

def dummy (d : Fin 5) : UInt8 := if d = 4 then 0 else UInt8.ofNat d.val

def pair (a b : Fin 5) : UInt8 :=
  dummy a ||| ((dummy b &&& 1) <<< 3) ||| ((dummy b &&& 2) <<< 1)

def low (i : Fin 2) : Fin 4 := ⟨i.val, by omega⟩
def high (i : Fin 2) : Fin 4 := ⟨i.val + 2, by omega⟩

structure Layout (c : Cells) (bits word : Nat) : Prop where
  fits : bits < 2^32 ∧ word < 2^32
  live : ∀ q x : Fin 4, bits.testBit (8*x.val + q.val) = decide (c q x ≠ 4)
  sink : ∀ x : Fin 4, bits.testBit (8*x.val + 7) = false
  packed : ∀ (q : Fin 4) (i : Fin 2),
    nibble word (q.val + 4*i.val) = pair (c q (low i)) (c q (high i))

private theorem digits (r n : Nat) (pos : 0 < r) (f : Nat → Nat) (small : ∀ i, f i < r) :
    ∃ z, z < r^n ∧ ∀ i < n, z / r^i % r = f i := by
  induction n generalizing f with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,read⟩ := ih (fun i => f (i+1)) (fun i => small (i+1))
    refine ⟨f 0 + r*z, ?_, ?_⟩
    · have h := Nat.mul_le_mul_left r (show z+1 ≤ r^n from hz)
      rw [Nat.mul_add, Nat.mul_one] at h
      rw [Nat.pow_succ']
      have := small 0
      omega
    · intro i hi
      cases i with
      | zero => rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small 0)]
      | succ i =>
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
            Nat.div_eq_of_lt (small 0), Nat.zero_add]
        exact read i (by omega)

/-- Every choice of sixteen successors has two fitting 32-bit immediates. -/
theorem layout (c : Cells) : ∃ bits word, Layout c bits word := by
  let flags := fun i : Nat =>
    if i%8 < 4 ∧ c ⟨i%4,by omega⟩ ⟨i/8%4,by omega⟩ ≠ 4 then 1 else 0
  let pairs := fun i : Nat =>
    let q : Fin 4 := ⟨i%4,by omega⟩
    let j : Fin 2 := ⟨i/4%2,by omega⟩
    (pair (c q (low j)) (c q (high j))).toNat
  have bounded : ∀ a b : Fin 5, (pair a b).toNat < 16 := by decide +kernel
  obtain ⟨b,hb,flag⟩ := digits 2 32 (by decide) flags (by intro i; unfold flags; split <;> decide)
  obtain ⟨w,hw,digit⟩ := digits 16 8 (by decide) pairs (fun _ => bounded _ _)
  refine ⟨b,w,⟨hb,hw⟩,?_,?_,?_⟩
  · intro q x
    rw [Nat.testBit_to_div_mod, flag _ (by omega)]
    simp [flags, show q.val%8 < 4 by omega,
      show (8*x.val+q.val)%4 = q.val by omega, show (8*x.val+q.val)/8%4 = x.val by omega]
  · intro x
    rw [Nat.testBit_to_div_mod, flag _ (by omega)]
    simp [flags, show ¬ (8*x.val+7)%8 < 4 by omega]
  · intro q i
    rw [nibble, Nat.shiftRight_eq_div_pow, Nat.pow_mul, digit _ (by omega)]
    simp [pairs, show (q.val+4*i.val)%4 = q.val by omega,
      show (q.val+4*i.val)/4%2 = i.val by omega]

def bankTag (x : UInt8) : UInt8 :=
  nibble (choose [(0,0xc840c840c840c840)] x) (x.toNat % 16)

def replace (n : Nat) (y : UInt8) := nibble n (y.toNat % 8)

/-- Window reads the original state. The tag is formed only afterwards. -/
def rules (bits word : Nat) : List Rule :=
  [.extra (.byte .temp (fun x _ => bankTag x)),
   .extra (.bit .input (select 0 4 1 bits true)),
   .base (.put .state (.logic .disj .state (.reg .temp))),
   .base (.put .input (.neg .input)),
   .base (.put .temp (.test .below .state (.reg .input))),
   .base (.emit .temp),
   .base (.put .temp (.test .above .state (.lit 7))),
   .base (.put .temp (.neg .temp)),
   .base (.put .temp (.logic .conj .temp (.lit 15))),
   .base (.put .temp (.logic .xor .temp (.lit 3))),
   .extra (.byte .state (fun _ => replace word)),
   .base (.put .state (.logic .conj .state (.reg .temp))),
   .base (.put .temp (.test .above .state (.lit 7))),
   .base (.put .state (.logic .xor .state (.reg .temp))),
   .extra (.byte .state (fun _ => replace 0x00323210)),
   .base (.put .state (.logic .disj .state (.reg .input)))]

theorem wellTyped (bits word : Nat) : RegisterRule.typed (rules bits word) = true := by
  rfl

def bit (b : Bool) : UInt8 := if b then 1 else 0

def unpack (upper : Bool) (n : UInt8) : UInt8 :=
  let v := n &&& (((-bit upper) &&& 15) ^^^ 3)
  replace 0x00323210 (v ^^^ bit (decide (v > 7)))

/-- Only the selected pair matters, even if one or both successors are faults. -/
theorem unpack_pair : ∀ (upper : Bool) (a b : Fin 5),
    unpack upper (pair a b) = dummy (if upper then b else a) := by decide +kernel

def finish (word : Nat) (tag : UInt8) (miss : Bool) : UInt8 × Bool :=
  let mask := -bit miss
  (unpack (decide (tag > 7)) (replace word tag) ||| mask, decide (tag < mask))

private theorem event (b : Bool) : decide (0 + (bit b).toNat = 1) = b := by
  cases b <;> rfl

theorem execute (bits word : Nat) (s x : UInt8) :
    step (rules bits word) s x =
      finish word (s ||| bankTag x) (select 0 4 1 bits true x s) :=
  Prod.ext rfl (event (decide ((s ||| bankTag x) < -bit (select 0 4 1 bits true x s))))

private theorem fault (word : Nat) (tag : UInt8) :
    finish word tag true = (255,decide (tag < 255)) := by
  refine Prod.ext ?_ rfl
  exact UInt8.toBitVec_inj.mp BitVec.or_allOnes

private theorem bounded (q : Fin 4) (x : UInt8) :
    (encode q.castSucc ||| bankTag x) < 255 := by
  have h : ∀ (s : Fin 4) (j : Fin 16),
      (encode s.castSucc ||| nibble 0xc840c840c840c840 j.val) < 255 := by decide +kernel
  have hz : (0 : UInt8) ≤ x := by simp [UInt8.le_iff_toNat_le]
  simpa [bankTag, choose, hz] using h q ⟨x.toNat % 16, by omega⟩

variable {c : Cells} {bits word : Nat}

private theorem active (l : Layout c bits word) (q x : Fin 4) :
    step (rules bits word) (encode q.castSucc) (UInt8.ofNat x.val) =
      (encode (c q x), decide (c q x = 4)) := by
  have ix : ∀ i : Fin 4, (UInt8.ofNat i.val).toNat = i.val := by decide
  have iq : ∀ i : Fin 4, (encode i.castSucc).toNat % 8 = i.val := by decide
  have miss : select 0 4 1 bits true (UInt8.ofNat x.val) (encode q.castSucc) =
      decide (c q x = 4) := by
    simp [select, ix, iq, x.isLt, l.live]
  rw [execute, miss]
  have bound := bounded q (UInt8.ofNat x.val)
  by_cases bad : c q x = 4
  · rw [bad, decide_eq_true rfl, fault, decide_eq_true bound]
    rfl
  have route : ∀ a b : Fin 4,
      let t := encode a.castSucc ||| bankTag (UInt8.ofNat b.val)
      t.toNat % 8 = a.val + 4*(b.val%2) ∧ decide (t > 7) = decide (b.val ≥ 2) := by
    decide +kernel
  let i : Fin 2 := ⟨x.val % 2, by omega⟩
  have slot : (if decide (x.val ≥ 2) then high i else low i) = x := by
    apply Fin.ext
    split <;> rename_i h <;> simp at h <;> simp [low, high, i] <;> omega
  obtain ⟨index, upper⟩ := route q x
  rw [decide_eq_false bad, finish, upper, replace, index, l.packed q i, unpack_pair,
      ← apply_ite (c q), slot]
  simp [bit, dummy, encode, bad]

/-- No assumption about reachability or the other fifteen decisions. -/
theorem agrees (l : Layout c bits word) :
    Fold.Agrees (source c) (step (rules bits word)) encode := by
  intro q x
  by_cases hq : q.val < 4
  · let a : Fin 4 := ⟨q.val,hq⟩
    have e : q = a.castSucc := rfl
    simp only [source, dif_pos hq]
    by_cases hx : x.toNat < 4
    · rw [dif_pos hx]
      simpa only [UInt8.ofNat_toNat] using active l a ⟨x.toNat,hx⟩
    · rw [dif_neg hx, e, execute]
      have m : select 0 4 1 bits true x (encode a.castSucc) = true := by simp [select,hx]
      rw [m, fault, decide_eq_true (bounded a x)]
      rfl
  · have e : q = 4 := by omega
    have m : select 0 4 1 bits true x 255 = true := by
      by_cases hx : x.toNat < 4
      · have off : bits.testBit (8*x.toNat+7) = false := l.sink ⟨x.toNat,hx⟩
        simp [select,hx,off]
      · simp [select,hx]
    have tag : (255 ||| bankTag x) = 255 := UInt8.toBitVec_inj.mp BitVec.allOnes_or
    rw [source, dif_neg hq, e, execute, show encode 4 = 255 by rfl, m, tag, fault]
    rfl

theorem run (l : Layout c bits word) (q : Fin 5) (xs : List UInt8) :
    Fold.run (step (rules bits word)) (encode q) xs =
      (encode (Fold.run (source c) q xs).1, (Fold.run (source c) q xs).2) :=
  Fold.run_encode _ _ _ (agrees l) q xs

theorem conforms (l : Layout c bits word) :
    Representation.conforms ⟨4,source c⟩ encode (step (rules bits word)) = true := by
  simp only [Representation.conforms, Bool.and_eq_true, beq_iff_eq,
    Representation.every_iff, Representation.bytes_iff, decide_eq_true_eq]
  have inj : ∀ i j : Fin 5, encode i = encode j → i = j := by decide +kernel
  exact ⟨rfl, fun i => ⟨inj i, agrees l i⟩⟩

#print axioms layout
#print axioms conforms
#print axioms run
end Splendida.FourColumns
