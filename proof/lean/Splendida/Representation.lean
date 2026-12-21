import Splendida.Traverse

/-! A small kernel-checkable receiver for EF01, FT01 and SF01.
    The table decodes directly to a step on a finite state type. There
    is no default state for a missing row or missing input byte. -/
namespace Splendida.Representation
open Traverse

def every : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k+1, p => p 0 && every k (fun i => p i.succ)

theorem every_iff (k : Nat) (p : Fin k → Bool) :
    every k p = true ↔ ∀ i, p i = true := by
  induction k with
  | zero => simp only [every, true_iff]; exact fun i => Fin.elim0 i
  | succ k ih => simp only [every, Bool.and_eq_true, ih, Fin.forall_fin_succ]

def allBytes (p : UInt8 → Bool) : Bool :=
  (List.range 256).all (fun b => p (UInt8.ofNat b))

theorem bytes_iff (p : UInt8 → Bool) :
    allBytes p = true ↔ ∀ b, p b = true := by
  rw [allBytes, List.all_eq_true]
  constructor
  · intro h b
    have t := h b.toNat (List.mem_range.mpr (UInt8.toNat_lt b))
    simpa only [UInt8.ofNat_toNat] using t
  · intro h i _; exact h _

abbrev Row (n : Nat) := UInt8 → Fin n × Bool

/-- Lower endpoints are implicit. Each successive endpoint must increase.
    Supplying the previous output rules out a redundant adjacent run. -/
def row (n : Nat) : Nat → Nat → Option (UInt8 × UInt8) → Bytes →
    Option (Row n × Bytes)
  | fuel+1, lo, before, hi :: next :: event :: more => do
    guard (lo ≤ hi.toNat ∧ event.toNat ≤ 1 ∧ before ≠ some (next,event))
    if h : next.toNat < n then
      let value : Fin n × Bool := (⟨next.toNat,h⟩, event == 1)
      if hi == 255 then return ((fun _ => value), more)
      else
        let (tail, rest) ← row n fuel (hi.toNat+1) (some (next,event)) more
        return ((fun b => if b ≤ hi then value else tail b), rest)
    else none
  | _, _, _, _ => none

def rows (n : Nat) : (left : Nat) → Bytes →
    Option ((Fin left → Row n) × Bytes)
  | 0, raw => some ((fun i => Fin.elim0 i), raw)
  | left+1, raw => do
    let (head,rest) ← row n 256 0 none raw
    let (tail,rest') ← rows n left rest
    return ((fun i => Fin.cases (motive:=fun _ => Row n) head tail i), rest')

structure Spec where
  last : UInt8
  rule : Fold.Step (Fin (last.toNat+1))

def readTable : Bytes → Option Spec
  | 0x46 :: 0x54 :: 0x30 :: 0x31 :: last :: data => do
    let n := last.toNat+1
    let (rule,rest) ← rows n n data
    guard rest.isEmpty
    return ⟨last,rule⟩
  | _ => none

def takeMap : (n : Nat) → Bytes → Option (Fin n → UInt8)
  | 0, [] => some fun i => Fin.elim0 i
  | n+1, b :: rest => do
    let tail ← takeMap n rest
    return fun i => Fin.cases (motive:=fun _ => UInt8) b tail i
  | _, _ => none

def mapFor (abi : Abi) (last : UInt8) : Bytes →
    Option (Fin (last.toNat+1) → UInt8)
  | 0x53 :: 0x46 :: 0x30 :: 0x31 :: a :: m :: bs => do
    guard (a = (if abi = .sysv then 1 else 2) ∧ m = last)
    takeMap (last.toNat+1) bs
  | _ => none

abbrev State (t : Spec) := Fin (t.last.toNat+1)

/-- A representation and its agreement with the receiver on every edge.
    Neither coverage by a test corpus nor reachability from state 0 suffices. -/
def conforms (t : Spec) (e : State t → UInt8) (op : Fold.Step UInt8) : Bool :=
  let n := t.last.toNat+1
  (e 0 == 0) && every n (fun s =>
    every n (fun z => decide (e s = e z → s = z)) &&
    allBytes (fun b => decide (op (e s) b = (e (t.rule s b).1, (t.rule s b).2))))

theorem agreement (t : Spec) (e : State t → UInt8) (op : Fold.Step UInt8)
    (h : conforms t e op = true) :
    e 0 = 0 ∧ (∀ x y, e x = e y → x = y) ∧ Fold.Agrees t.rule op e := by
  simp only [conforms, Bool.and_eq_true, beq_iff_eq, every_iff, bytes_iff,
    decide_eq_true_eq] at h
  exact ⟨h.1, fun x => (h.2 x).1, fun s => (h.2 s).2⟩

def check (abi : Abi) (image table cert : Bytes) : Bool :=
  match decode abi image, readTable table with
  | some p, some t =>
    match mapFor abi t.last cert with
    | some e => conforms t e (Register.step p)
    | none => false
  | _, _ => false

/-- The checked claim is indexed by the ABI and three exact input strings.
    The interpretation uses the full modeled traversal of the input, including
    the empty case, with the receiver's chosen initial state. -/
def Claim (a : Abi) (image table cert : Bytes) : Prop :=
  ∃ (p : List Register.Instruction) (t : Spec) (e : State t → UInt8),
    decode a image = some p ∧ readTable table = some t ∧
    mapFor a t.last cert = some e ∧ Register.typed p = true ∧
    e 0 = 0 ∧ (∀ x y, e x = e y → x = y) ∧
    ∀ (s : State t) (xs : List UInt8),
      Fold.run (Register.step p) (e s) xs =
        (e (Fold.run t.rule s xs).1, (Fold.run t.rule s xs).2)

theorem sound (a : Abi) (image table cert : Bytes)
    (ok : check a image table cert = true) : Claim a image table cert := by
  unfold check at ok
  split at ok
  next p t code spec =>
    split at ok
    next e repr =>
      obtain ⟨zero,inj,matchs⟩ := agreement t e (Register.step p) ok
      exact ⟨p,t,e,code,spec,repr,decode_typed code,zero,inj,
             Fold.run_encode t.rule (Register.step p) e matchs⟩
    next => contradiction
  next => contradiction

#print axioms sound
end Splendida.Representation
