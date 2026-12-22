import Splendida.CheckedRun

/-! EF01 register-width refinement for a decoded ordinary body.
    State and input start with MOVZX. R11 can hold any 64-bit value.
    An invariant is required only for live lanes at rule boundaries. -/
namespace Splendida.RegisterWidth
open Register

abbrev Lane := BitVec 64
abbrev DWord := BitVec 32

def byte (x : Lane) : BitVec 8 := x.truncate 8
def dword (x : Lane) : DWord := x.truncate 32
def upper (x : Lane) : BitVec 56 := x.extractLsb' 8 56
def put8 (old : Lane) (x : BitVec 8) : Lane := upper old ++ x
def put32 (x : DWord) : Lane := x.zeroExtend 64
def movzx (x : BitVec 8) : Lane := put32 (x.zeroExtend 32)
def extend (x : UInt8) : Lane := x.toBitVec.zeroExtend 64

theorem put8_retains (old : Lane) (x : BitVec 8) :
    upper (put8 old x) = upper old := by
  exact (BitVec.extractLsb'_append_eq_of_le (xhi := upper old) (xlo := x)
    (len := 56) (start := 8) (by decide)).trans BitVec.extractLsb'_eq_self

theorem byte_put8 (old : Lane) (b : BitVec 8) : byte (put8 old b) = b := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 8 (upper old ++ b)).toNat = b.toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt b.isLt]
  have h := b.isLt
  omega

@[simp] theorem movzx_byte (x : UInt8) : movzx x.toBitVec = extend x := by
  simp [movzx, put32, extend]

@[simp] theorem byte_extend (x : UInt8) : byte (extend x) = x.toBitVec := by
  simp [byte, extend]

@[simp] theorem dword_extend (x : UInt8) :
    dword (extend x) = x.toBitVec.zeroExtend 32 := by
  simp [dword, extend]

@[simp] theorem dword_put32 (x : DWord) : dword (put32 x) = x := by
  simp [dword, put32]

@[simp] theorem nat_extend (x : UInt8) : (extend x).toNat = x.toNat := by
  have h := UInt8.toNat_lt x
  simp [extend, Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega)]

@[simp] theorem nat_extend32 (x : UInt8) :
    (x.toBitVec.zeroExtend 32).toNat = x.toNat := by
  have h := UInt8.toNat_lt x
  simp [Nat.mod_eq_of_lt (show x.toNat < 2^32 by omega)]

@[simp] theorem upper_extend (x : UInt8) : upper (extend x) = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [upper, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (UInt8.toNat_lt x)]

@[simp] theorem put8_extend (x y : UInt8) :
    put8 (extend x) y.toBitVec = extend y := by
  rw [put8, upper_extend, extend, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_eq_append (by decide)]
  rfl

def logic {n : Nat} (op : Operator) (x y : BitVec n) : BitVec n :=
  match op with
  | .conj => x &&& y
  | .disj => x ||| y
  | .xor => x ^^^ y

/-- Only the unsigned borrow and equality flags feed these six conditions. -/
def flags {n : Nat} (op : Condition) (x y : BitVec n) : Bool :=
  let cf := decide (x.toNat < y.toNat)
  let zf := decide (x.toNat = y.toNat)
  match op with
  | .below => cf
  | .ge => !cf
  | .eq => zf
  | .ne => !zf
  | .le => cf || zf
  | .above => !(cf || zf)

theorem flags_eq {n : Nat} (op : Condition) {x y : BitVec n} {u v : UInt8}
    (hx : x.toNat = u.toNat) (hy : y.toNat = v.toNat) :
    flags op x y = op.holds u v := by
  cases op <;> apply Bool.eq_iff_iff.mpr <;>
    simp [flags, hx, hy, Condition.holds, UInt8.lt_iff_toNat_lt,
      UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, ge_iff_le, gt_iff_lt] <;> omega

/-- Register-register logic and comparison use dwords. Immediate versions
    operate on bytes. SETcc always writes just the low destination byte. -/
def value (f : File Lane) (d : Reg) : Expr → Lane
  | .copy s => put32 (dword (f s))
  | .neg s => put8 (f d) (-(byte (f s)))
  | .logic op s (.reg r) => put32 (logic op (dword (f s)) (dword (f r)))
  | .logic op s (.lit k) => put8 (f d) (logic op (byte (f s)) k.toBitVec)
  | .test op s y =>
    let yes := match y with
      | .reg r => flags op (dword (f s)) (dword (f r))
      | .lit k => flags op (byte (f s)) k.toBitVec
    put8 (f d) (if yes then 1 else 0)

structure CPU where
  lanes : File Lane
  tally : Lane

def tick (m : CPU) : Instruction → CPU
  | .put d e => {m with lanes := write m.lanes d (value m.lanes d e)}
  | .emit s => {m with tally := put32 (dword m.tally + dword (m.lanes s))}

def execute (p : List Instruction) (m : CPU) : CPU := p.foldl tick m

/-- The tally is an actual EAX result. The separate starting count lets
    the same invariant hold at every iteration of a scan. -/
structure Refines (n : DWord) (t : Typing) (v : Run) (m : CPU) : Prop where
  valid : Related t v v
  reads : ∀ r, t.lanes r ≠ .dead → m.lanes r = extend (v.lanes r)
  count : m.tally = put32 (n + BitVec.ofNat 32 v.count)

variable {n : DWord} {t : Typing} {v : Run} {m : CPU}

theorem high_zero (h : Refines n t v m) (r : Reg) (alive : t.lanes r ≠ .dead) :
    upper (m.lanes r) = 0 := by
  rw [h.reads r alive, upper_extend]


theorem value_eq (h : Refines n t v m) (d : Reg) (e : Expr)
    (ready : e.ready t.lanes d = true) :
    value m.lanes d e = extend (e.val v.lanes) := by
  cases e with
  | copy s =>
    simp [value, h.reads s (of_decide_eq_true ready), Expr.val, put32, extend, dword]
  | neg s =>
    simp only [Expr.ready, Bool.and_eq_true, live, decide_eq_true_eq] at ready
    rw [value, h.reads d ready.1, h.reads s ready.2, byte_extend, ← UInt8.toBitVec_neg,
      put8_extend, Expr.val]
  | logic op s y =>
    simp only [Expr.ready, Bool.and_eq_true, live, decide_eq_true_eq] at ready
    cases y with
    | reg r =>
      have right := h.reads r (of_decide_eq_true ready.2)
      cases op <;> simp [value, logic, Expr.val, Arg.val, h.reads s ready.1.2,
        right, put32, dword, extend]
    | lit k =>
      rw [value, h.reads d ready.1.1, h.reads s ready.1.2, byte_extend]
      cases op <;> exact put8_extend _ _
  | test op s y =>
    simp only [Expr.ready, Bool.and_eq_true, live, decide_eq_true_eq] at ready
    cases y with
    | reg r =>
      have right := h.reads r (of_decide_eq_true ready.2)
      simp only [value, Expr.val, Arg.val, h.reads d ready.1.1, h.reads s ready.1.2,
        right, dword_extend, flags_eq op (nat_extend32 _) (nat_extend32 _)]
      split <;> exact put8_extend _ _
    | lit k =>
      simp only [value, Expr.val, Arg.val, h.reads d ready.1.1, h.reads s ready.1.2,
        byte_extend, flags_eq op (UInt8.toNat_toBitVec _) (UInt8.toNat_toBitVec _)]
      split <;> exact put8_extend _ _

theorem preserve (h : Refines n t v m) (i : Instruction) (u : Typing)
    (ok : inferOne t i = some u) :
    Refines n u (runOne v i) (tick m i) := by
  refine ⟨Register.preserve h.valid i u ok, ?_, ?_⟩
  · intro r alive
    cases i with
    | put d e =>
      simp only [inferOne] at ok
      split at ok
      next ready =>
        cases ok
        by_cases eq : r = d
        · simpa only [tick, runOne, write, if_pos eq] using value_eq h d e ready
        · simpa only [tick, runOne, write, if_neg eq] using
            h.reads r (by simpa only [write, if_neg eq] using alive)
      next => contradiction
    | emit s =>
      simp only [inferOne] at ok
      split at ok
      · cases ok; exact h.reads r alive
      · contradiction
  · cases i with
    | put => exact h.count
    | emit s =>
      simp only [inferOne] at ok
      split at ok
      next ready =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ready
        have liveS := h.reads s (by simp [ready.2])
        simp only [tick, runOne, h.count, dword_put32, liveS, dword_extend,
          BitVec.ofNat_add, BitVec.add_assoc]
        rw [← UInt8.toNat_toBitVec, BitVec.ofNat_toNat]
      next => contradiction

theorem progress (h : Refines n t v m) (p : List Instruction) (u : Typing)
    (ok : infer t p = some u) :
    Refines n u (eval v p) (execute p m) := by
  induction p generalizing t v m with
  | nil =>
    cases ok
    exact h
  | cons i p ih =>
    obtain ⟨t', one, rest⟩ := Option.bind_eq_some.mp ok
    exact ih (preserve h i t' one) rest


/-- Reload only R8. State passes through unchanged and R11 is never cleared
    by the traversal. The proof must work with whatever its last value was. -/
def reload (state : Lane) (x : UInt8) (scratch tally : Lane) : CPU :=
  ⟨fun | .input => movzx x.toBitVec | .state => state | .temp => scratch, tally⟩

def entry (n : DWord) (s x : UInt8) (scratch : Lane) : CPU :=
  reload (extend s) x scratch (put32 n)

theorem entry_refines (n : DWord) (s x : UInt8) (scratch : Lane) :
    Refines n start (enter s x 0) (entry n s x scratch) := by
  refine ⟨enter_related s x 0 0, ?_, ?_⟩
  · intro r; cases r <;> simp [entry, reload, start, enter]
  · change put32 n = put32 (n + 0#32)
    rw [BitVec.add_zero]

/-- A body takes a byte and adds the indicated bit to a dword tally.
    This interface also supports ER01's extended list of rules. -/
def IsStep (body : CPU → CPU) (rule : Fold.Step UInt8) : Prop :=
  ∀ (n : DWord) (s x : UInt8) (scratch : Lane),
    let after := body (entry n s x scratch)
    after.lanes .state = extend (rule s x).1 ∧
    after.tally = put32 (n + BitVec.ofNat 32 (Fold.weight (rule s x).2))

theorem output (h : Refines n t v m) {pair : UInt8 × Bool}
    (eq : (v.lanes .state, v.count) = (pair.1, Fold.weight pair.2)) :
    m.lanes .state = extend pair.1 ∧
    m.tally = put32 (n + BitVec.ofNat 32 (Fold.weight pair.2)) := by
  obtain ⟨hs,hc⟩ := Prod.mk.inj eq
  rw [h.reads .state h.valid.state, h.count, hs, hc]
  exact ⟨rfl,rfl⟩

theorem ordinary {p : List Instruction} (ok : typed p = true) :
    IsStep (execute p) (step p) := by
  intro n s x scratch
  cases hi : infer start p with
  | none => simp [typed, hi] at ok
  | some t =>
    exact output (progress (entry_refines n s x scratch) p t hi) (exact_event ok s x 0)

theorem accepted {a : Traverse.Abi} {image : Traverse.Bytes} {p : List Instruction}
    (ok : Traverse.decode a image = some p) : IsStep (execute p) (step p) :=
  ordinary (Traverse.decode_typed ok)

def Clean (body : CPU → CPU) (t : Typing) : Prop :=
  ∀ (n : DWord) (s x : UInt8) (scratch : Lane) (r : Reg), t.lanes r ≠ .dead →
    upper ((body (entry n s x scratch)).lanes r) = 0

private theorem infer_prefix (pre post : List Instruction) (t u : Typing)
    (h : infer t (pre ++ post) = some u) : ∃ y, infer t pre = some y := by
  induction pre generalizing t with
  | nil => exact ⟨t,rfl⟩
  | cons i pre ih =>
    obtain ⟨a,one,rest⟩ := Option.bind_eq_some.mp h
    obtain ⟨y,done⟩ := ih a rest
    exact ⟨y,by simp [infer,one,done]⟩

/-- Any split of a decoded EF01 body is a rule boundary, including the
    split before the first instruction when the temporary is still dead. -/
theorem boundary {a : Traverse.Abi} {image : Traverse.Bytes}
    {pre post : List Instruction} (ok : Traverse.decode a image = some (pre ++ post)) :
    ∃ t, infer start pre = some t ∧ Clean (execute pre) t := by
  cases full : infer start (pre ++ post) with
  | none =>
    have valid := Traverse.decode_typed ok
    simp [typed,full] at valid
  | some u =>
    obtain ⟨ty,ready⟩ := infer_prefix pre post start u full
    exact ⟨ty,ready,fun n s x scratch =>
      high_zero (progress (entry_refines n s x scratch) pre ty ready)⟩

/-- This traversal consumes a supplied list. Addressing and the control
    envelope are separate from the register and counter simulation. -/
def walk (body : CPU → CPU) (m : CPU) : List UInt8 → CPU
  | [] => m
  | x :: xs =>
    let loaded := reload (m.lanes .state) x (m.lanes .temp) m.tally
    walk body (body loaded) xs

theorem walk_eq {body : CPU → CPU} {rule : Fold.Step UInt8} (ok : IsStep body rule)
    (xs : List UInt8) (s : UInt8) (n : DWord) (m : CPU)
    (hs : m.lanes .state = extend s) (hn : m.tally = put32 n) :
    let out := Fold.run rule s xs
    let final := walk body m xs
    final.lanes .state = extend out.1 ∧
    final.tally = put32 (n + BitVec.ofNat 32 out.2) := by
  induction xs generalizing s n m with
  | nil =>
    change m.lanes .state = extend s ∧ m.tally = put32 (n + 0#32)
    rw [BitVec.add_zero]; exact ⟨hs,hn⟩
  | cons x xs ih =>
    have ⟨st,ct⟩ := ok n s x (m.lanes .temp)
    simp only [walk, hs, hn, Fold.run, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ih _ _ _ st ct

def beginScan (old : File Lane) (arg : Lane) : CPU :=
  ⟨write old .state (movzx (byte arg)), 0⟩

def finish (m : CPU) : Lane := (m.lanes .state <<< 32) ||| m.tally

theorem pack (s : UInt8) (count : Nat) (hc : count < 2^32) :
    ((extend s <<< 32) ||| put32 (BitVec.ofNat 32 count)).toNat =
      CheckedRun.packed s count := by
  have hs := UInt8.toNat_lt s
  have stateFit : s.toNat * 2^32 < 2^64 := by omega
  have countFit : count < 2^64 := by omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, nat_extend, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt stateFit, put32, BitVec.zeroExtend_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt countFit]
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hc, CheckedRun.packed]
  omega

theorem scan {body : CPU → CPU} {rule : Fold.Step UInt8} (ok : IsStep body rule)
    (old : File Lane) (arg : Lane) (s : UInt8) (seed : byte arg = s.toBitVec)
    (xs : List UInt8) (fit : xs.length < 2^32) :
    let out := Fold.run rule s xs
    let m := walk body (beginScan old arg) xs
    m.lanes .state = extend out.1 ∧ m.tally.toNat = out.2 ∧
      (finish m).toNat = CheckedRun.packed out.1 out.2 := by
  have ⟨st,ct⟩ := walk_eq ok xs s 0#32 (beginScan old arg)
    (by simp [beginScan, write, seed]) rfl
  rw [BitVec.zero_add] at ct
  have h := Nat.lt_of_le_of_lt (Fold.count_le_length rule s xs) fit
  refine ⟨st, ?_, ?_⟩
  · rw [ct]
    simp only [put32, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (show (Fold.run rule s xs).2 < 2^64 by omega)]
  · rw [finish, st, ct]
    exact pack _ _ h

open Representation

/-- A policy-relative result for a complete scan, including zero bytes
    and unconstrained bits outside the caller's low seed byte. -/
def Implements (body : CPU → CPU) (t : Spec) (e : State t → UInt8) : Prop :=
  ∀ (old : File Lane) (arg : Lane) (s : State t), byte arg = (e s).toBitVec →
    ∀ (xs : List UInt8), xs.length < 2^32 →
      let out := Fold.run t.rule s xs
      let m := walk body (beginScan old arg) xs
      m.lanes .state = extend (e out.1) ∧ m.tally.toNat = out.2 ∧
        (finish m).toNat = CheckedRun.packed (e out.1) out.2

theorem implements_of_agreement {body : CPU → CPU} {rule : Fold.Step UInt8}
    (ok : IsStep body rule) {t : Spec} {e : State t → UInt8}
    (agreement : ∀ s xs, Fold.run rule (e s) xs =
      (e (Fold.run t.rule s xs).1, (Fold.run t.rule s xs).2)) :
    Implements body t e := by
  intro old arg s seed xs fit
  simpa only [agreement] using scan ok old arg (e s) seed xs fit

theorem checked {a : Traverse.Abi} {image table cert : Traverse.Bytes}
    (ok : Representation.check a image table cert = true) :
    ∃ (p : List Instruction) (t : Spec) (e : State t → UInt8),
      Traverse.decode a image = some p ∧ readTable table = some t ∧
      mapFor a t.last cert = some e ∧ Implements (execute p) t e := by
  obtain ⟨p,t,e,img,tbl,rep,_,_,_,ag⟩ := Representation.sound a image table cert ok
  exact ⟨p,t,e,img,tbl,rep,implements_of_agreement (accepted img) ag⟩

#print axioms high_zero
#print axioms progress
#print axioms boundary
#print axioms checked
end Splendida.RegisterWidth
