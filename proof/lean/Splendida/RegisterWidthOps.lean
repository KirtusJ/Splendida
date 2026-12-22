import Splendida.RegisterWidth
import Splendida.RegisterImage

/-! The ER01 compound rules deliberately use wider intermediates.
    Their low-byte interpretation is derived here, at the end of each rule.
    The non-lane temporary RCX is local to each computation. -/
namespace Splendida.RegisterWidth.ER
open Register

/-- A variable shift reads CL after the preceding write to ECX. -/
def clCount (width : Nat) (ecx : DWord) : Nat :=
  (byte (put32 ecx)).toNat % width

/-- Taking CL first preserves the five or six low bits used by the shift. -/
theorem clCount_eq {width : Nat} (small : width ∣ 256) (ecx : DWord) :
    clCount width ecx = ecx.toNat % width := by
  have h := ecx.isLt
  rw [clCount, byte, put32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show ecx.toNat < 2^64 by omega)]
  exact Nat.mod_mod_of_dvd _ small

/-- CMP R8B,cut followed by MOV RCX,word and CMOVAE R11,RCX. -/
def chooseWord (x acc : Lane) (row : UInt8 × Nat) : Lane :=
  if flags .ge (byte x) row.1.toBitVec then BitVec.ofNat 64 row.2 else acc

def bankWord (rows : List (UInt8 × Nat)) (x : Lane) : Lane :=
  rows.foldl (chooseWord x) (put32 0)

def bank (rows : List (UInt8 × Nat)) (x : Lane) : Lane :=
  let count := clCount 64 (dword x <<< 2)
  put32 (dword (bankWord rows x >>> count) &&& 15)

def replaceState (bits : Nat) (y : Lane) : Lane :=
  let count := clCount 32 (dword y <<< 2)
  put32 ((BitVec.ofNat 32 bits >>> count) &&& 15)

private theorem choose_eq (rows : List (UInt8 × Nat)) (x : UInt8) (start : Nat) :
    rows.foldl (chooseWord (extend x)) (BitVec.ofNat 64 start) =
      BitVec.ofNat 64 (rows.foldl
        (fun acc row => if row.1 ≤ x then row.2 else acc) start) := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.foldl_cons, chooseWord, byte_extend,
      flags_eq .ge (UInt8.toNat_toBitVec _) (UInt8.toNat_toBitVec _),
      Condition.holds, ge_iff_le, decide_eq_true_eq]
    split <;> exact ih _

theorem bankWord_eq (rows : List (UInt8 × Nat)) (x : UInt8) :
    bankWord rows (extend x) = BitVec.ofNat 64 (RegisterImage.choose rows x) :=
  choose_eq rows x 0

private theorem shift_count (x : UInt8) (slots : Nat) :
    (dword (extend x) <<< 2).toNat % (4 * slots) = 4 * (x.toNat % slots) := by
  have hx := UInt8.toNat_lt x
  rw [BitVec.toNat_shiftLeft, dword_extend, nat_extend32, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show x.toNat * 2^2 < 2^32 by omega), Nat.mul_comm]
  exact Nat.mul_mod_mul_left 4 _ _

private theorem low_mask (n : Nat) :
    (n &&& 15) = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4

private theorem low_nibble (x : DWord) :
    put32 (x &&& 15) = extend (UInt8.ofNat (x.toNat % 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [nat_extend, UInt8.toNat_ofNat', put32, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_and]
  change (x.toNat &&& 15) % 2^64 = x.toNat % 16 % 256
  rw [low_mask]
  omega

/-- Extracting an in-range nibble commutes with the original literal's
    truncation to the machine operand width. -/
private theorem nibble_shift {w i : Nat} (bits : Nat) (fit : 4*i + 4 ≤ w) :
    (BitVec.ofNat w bits >>> (4*i)).toNat % 16 = (bits >>> (4*i)) % 16 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
  have dvd : 2^(4*i) * 16 ∣ 2^w := by
    have h := Nat.pow_dvd_pow 2 fit
    rw [Nat.pow_add] at h
    exact h
  rw [Nat.mod_mod_of_dvd _ dvd]

theorem bank_eq (rows : List (UInt8 × Nat)) (x : UInt8) :
    bank rows (extend x) =
      extend (RegisterImage.nibble (RegisterImage.choose rows x) (x.toNat % 16)) := by
  rw [bank, clCount_eq (show 64 ∣ 256 by decide), low_nibble, bankWord_eq, shift_count x 16, dword,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd _ (show 16 ∣ 2^32 by decide), nibble_shift _ (by omega)]
  rfl

theorem replace_eq (bits : Nat) (y : UInt8) :
    replaceState bits (extend y) = extend (RegisterImage.nibble bits (y.toNat % 8)) := by
  rw [replaceState, clCount_eq (show 32 ∣ 256 by decide), low_nibble, shift_count y 8,
      nibble_shift _ (by omega)]
  rfl

/-- ECX after wrapping SUB. CMP compares the dword, even on underflow. -/
def diff (base : Nat) (x : Lane) : DWord := dword x - BitVec.ofNat 32 base

def maskWord (base width bits : Nat) (x : Lane) : DWord :=
  let cf := decide ((diff base x).toNat < (BitVec.ofNat 32 width).toNat)
  let spread := dword x - dword x - (if cf then 1 else 0)
  spread &&& BitVec.ofNat 32 bits

def windowWord (base width shift bits : Nat) (x : Lane) : DWord :=
  let group := diff base x >>> (shift % 32)
  maskWord base width bits x >>> clCount 32 (group <<< 3)

def windowBit (base width shift bits : Nat) (x y : Lane) : Bool :=
  let index := dword y &&& 7
  (windowWord base width shift bits x).toNat.testBit (index.toNat % 32)

/-- SETB/SETAE can leave part of the shifted table in R8D. The following
    MOVZX R8D,R8B is essential to produce a clean lane. -/
def beforeMovzx (base width shift bits : Nat) (invert : Bool) (x y : Lane) : Lane :=
  let bit := windowBit base width shift bits x y != invert
  put8 (put32 (windowWord base width shift bits x)) (if bit then 1 else 0)

def window (base width shift bits : Nat) (invert : Bool) (x y : Lane) : Lane :=
  movzx (byte (beforeMovzx base width shift bits invert x y))

private theorem diff_eq (base : Nat) (x : UInt8) (hb : base ≤ 256) :
    (diff base (extend x)).toNat =
      (2^32 - base + x.toNat) % 2^32 := by
  rw [diff, BitVec.toNat_sub, BitVec.toNat_ofNat, dword_extend, nat_extend32,
    Nat.mod_eq_of_lt (show base < 2^32 by omega)]

theorem maskWord_eq (base width bits : Nat) (x : UInt8) (hb : base + width ≤ 256) :
    maskWord base width bits (extend x) =
      if base ≤ x.toNat ∧ x.toNat < base + width then BitVec.ofNat 32 bits else 0 := by
  have hx := UInt8.toNat_lt x
  have hit : (diff base (extend x)).toNat < (BitVec.ofNat 32 width).toNat ↔
      base ≤ x.toNat ∧ x.toNat < base + width := by
    rw [diff_eq base x (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show width < 2^32 by omega)]
    omega
  simp only [maskWord, hit, decide_eq_true_eq, BitVec.sub_self]
  split
  · exact BitVec.allOnes_and
  · exact BitVec.zero_and

private theorem within_shift (base shift : Nat) (x : UInt8) (d : shift ≤ 6)
    (ok : base ≤ x.toNat ∧ x.toNat < base + 4 * 2^shift) :
    let i := (x.toNat - base) / 2^shift
    (((diff base (extend x) >>> (shift % 32)) <<< 3).toNat % 32) = 8 * i ∧ i < 4 := by
  intro i
  have hx := UInt8.toNat_lt x
  have hi : i < 4 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)).mpr (by omega)
  have heq : (diff base (extend x)).toNat = x.toNat - base := by
    rw [diff_eq base x (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (show shift < 32 by omega), BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, heq, Nat.shiftLeft_eq]
  change (i * 8 % 2^32) % 32 = 8 * i ∧ i < 4
  omega

private theorem index_eq (y : UInt8) :
    (dword (extend y) &&& 7).toNat % 32 = y.toNat % 8 := by
  rw [BitVec.toNat_and, dword_extend, nat_extend32]
  change (y.toNat &&& (2^3 - 1)) % 32 = y.toNat % 8
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem windowBit_eq (base width shift bits : Nat) (x y : UInt8)
    (d : shift ≤ 6) (size : width = 4 * 2^shift) (fit : base + width ≤ 256) :
    windowBit base width shift bits (extend x) (extend y) =
      (decide (base ≤ x.toNat ∧ x.toNat < base + width) &&
        bits.testBit (8 * ((x.toNat - base) / 2^shift) + y.toNat % 8)) := by
  simp only [windowBit, windowWord, clCount_eq (show 32 ∣ 256 by decide), index_eq,
    maskWord_eq _ _ _ _ fit]
  split
  next hit =>
    have ⟨count, small⟩ := within_shift base shift x d (by rw [← size]; exact hit)
    rw [count, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, decide_eq_true hit,
      decide_eq_true (show 8 * ((x.toNat - base) / 2^shift) + y.toNat % 8 < 32 by omega)]
  next miss =>
    simp [miss]

theorem window_eq (base width shift bits : Nat) (invert : Bool) (x y : UInt8)
    (d : shift ≤ 6) (size : width = 4 * 2^shift) (fit : base + width ≤ 256) :
    window base width shift bits invert (extend x) (extend y) =
      extend (if RegisterImage.select base width (2^shift) bits invert x y then 1 else 0) := by
  simp only [window, beforeMovzx, byte_put8, windowBit_eq _ _ _ _ x y d size fit,
    RegisterImage.select]
  split <;> rfl


/-- Keep the immediate values that the original ER01 decoder packages into
    closed functions. The wider execution uses only these literals. -/
inductive Op where
  | base (i : Instruction)
  | bank (rows : List (UInt8 × Nat))
  | window (base width shift bits : Nat) (invert : Bool)
  | replaceState (bits : Nat)
  deriving DecidableEq, Repr

def Op.erase : Op → RegisterRule.Rule
  | .base i => .base i
  | .bank rows => .extra (.byte .temp (fun x _ =>
      RegisterImage.nibble (RegisterImage.choose rows x) (x.toNat % 16)))
  | .window lo width shift bits invert =>
      .extra (.bit .input (RegisterImage.select lo width (2^shift) bits invert))
  | .replaceState bits => .extra (.byte .state (fun _ y =>
      RegisterImage.nibble bits (y.toNat % 8)))

/-- These are exactly the bounds used in the window proof. The two
    nibble identities above hold for arbitrary tables and constants. -/
def Op.Valid : Op → Prop
  | .window lo width shift _ _ =>
    shift ≤ 6 ∧ width = 4 * 2^shift ∧ lo + width ≤ 256
  | _ => True

def update (m : CPU) (dest : Reg) (f : Lane → Lane → Lane) : CPU :=
  {m with lanes := write m.lanes dest (f (m.lanes .input) (m.lanes .state))}

def tick (m : CPU) : Op → CPU
  | .base i => RegisterWidth.tick m i
  | .bank rows => update m .temp (fun x _ => bank rows x)
  | .window lo width shift bits inv => update m .input (window lo width shift bits inv)
  | .replaceState bits => update m .state (fun _ y => replaceState bits y)

def execute (p : List Op) (m : CPU) : CPU := p.foldl tick m

variable {n : DWord} {t : Typing} {v : Run} {m : CPU}

private theorem extra (h : Refines n t v m) (e : RegisterRule.Extra)
    (f : Lane → Lane → Lane)
    (eqv : ∀ x y, f (extend x) (extend y) = extend (e.out x y))
    {u : Typing} (ok : RegisterRule.advance t (.extra e) = some u) :
    Refines n u (e.put v) (update m e.dst f) := by
  refine ⟨RegisterRule.preserve h.valid (.extra e) u ok, ?_, h.count⟩
  simp only [RegisterRule.advance] at ok
  split at ok
  next ready =>
    cases ok
    intro r alive
    by_cases same : r = e.dst
    · simp only [update, RegisterRule.Extra.put, write, if_pos same,
        h.reads .input (of_decide_eq_true ready), h.reads .state h.valid.state, eqv]
    · simpa only [update, RegisterRule.Extra.put, write, if_neg same] using
        h.reads r (by simpa only [write, if_neg same] using alive)
  next => contradiction

theorem preserve (h : Refines n t v m) (op : Op) (good : op.Valid)
    {u : Typing} (ok : RegisterRule.advance t op.erase = some u) :
    Refines n u (RegisterRule.apply v op.erase) (tick m op) := by
  cases op with
  | base i => exact RegisterWidth.preserve h i u ok
  | bank rows =>
    simp only [Op.erase] at ok
    refine extra h _ (fun x _ => bank rows x) ?_ ok
    exact fun x _ => bank_eq rows x
  | replaceState bits =>
    simp only [Op.erase] at ok
    refine extra h _ (fun _ y => replaceState bits y) ?_ ok
    exact fun _ y => replace_eq bits y
  | window lo width shift bits inv =>
    simp only [Op.erase] at ok
    refine extra h _ (window lo width shift bits inv) ?_ ok
    exact fun x y => window_eq lo width shift bits inv x y good.1 good.2.1 good.2.2

theorem progress (h : Refines n t v m) (p : List Op) (good : ∀ op ∈ p, op.Valid)
    {u : Typing} (ok : RegisterRule.typeOf t (p.map Op.erase) = some u) :
    Refines n u (RegisterRule.run v (p.map Op.erase)) (execute p m) := by
  induction p generalizing t v m with
  | nil =>
    cases ok
    exact h
  | cons op p ih =>
    obtain ⟨t', one, rest⟩ := Option.bind_eq_some.mp ok
    exact ih (preserve h op (good op (by simp)) one) (fun a ha => good a (by simp [ha])) rest

theorem simulates {p : List Op} (good : ∀ op ∈ p, op.Valid)
    (ok : RegisterRule.typed (p.map Op.erase) = true) :
    IsStep (execute p) (RegisterRule.step (p.map Op.erase)) := by
  intro n s x scratch
  cases hi : RegisterRule.typeOf start (p.map Op.erase) with
  | none => simp [RegisterRule.typed, hi] at ok
  | some u =>
    exact output (progress (entry_refines n s x scratch) p good hi)
      (RegisterRule.sound ok s x 0).2.2

#print axioms clCount_eq
#print axioms bank_eq
#print axioms replace_eq
#print axioms window_eq
#print axioms simulates
end Splendida.RegisterWidth.ER
