import Splendida.Representation
import Splendida.Relation
import Splendida.Difference

/-! SC01 and SD01 only concern counts from zero. No exchange of state
    representations is claimed. This receiver directly checks every
    related pair, independently of the fast anchor comparison in Rust. -/
namespace Splendida.Observation
open Traverse Representation Fold

abbrev Side := List (UInt8 × UInt8)

structure Classes where
  left : Side
  right : Side

def number : Abi → UInt8
  | .sysv => 1
  | .windows => 2

def side (limit : Nat) : Nat → Nat → Bytes → Option (Side × Bytes)
  | 0, _, raw => some ([],raw)
  | n+1, low, s :: c :: rest => do
    guard (low ≤ s.toNat ∧ s.toNat ≤ limit)
    let (tail,more) ← side limit n (s.toNat+1) rest
    return ((s,c) :: tail,more)
  | _, _, _ => none

def classes (abi : Abi) (last : UInt8) : Bytes → Option Classes
  | 0x53 :: 0x43 :: 0x30 :: 0x31 :: a :: m :: l :: r :: data => do
    guard (a = number abi ∧ m = last)
    let (left,x) ← side last.toNat (l.toNat+1) 0 data
    let (right,y) ← side 255 (r.toNat+1) 0 x
    guard y.isEmpty
    guard (left.head? = some (0,0) ∧ right.head? = some (0,0))
    guard (left.all fun (s,c) => decide (c ≤ s) && right.any (fun p => p.2 == c))
    guard (right.all fun (_,c) => left.lookup c == some c)
    return ⟨left,right⟩
  | _ => none

def word (abi : Abi) (last : UInt8) : Bytes → Option Bytes
  | 0x53 :: 0x44 :: 0x30 :: 0x31 :: a :: w => do
    guard (a = number abi ∧ 0 < w.length ∧ w.length ≤ last.toNat + 256)
    return w
  | _ => none

def related (t : Spec) (c : Classes) (s : State t) (b : UInt8) : Bool :=
  match c.left.lookup (UInt8.ofNat s.val) with
  | some k => c.right.lookup b == some k
  | none => false

def closed (t : Spec) (c : Classes) (op : Step UInt8) : Bool :=
  related t c 0 0 && every (t.last.toNat+1) fun s =>
    allBytes fun r =>
      if related t c s r then
        allBytes fun b =>
          let l' := t.rule s b
          let r' := op r b
          decide (l'.2 = r'.2) && related t c l'.1 r'.1
      else true

theorem respect (t : Spec) (c : Classes) (op : Step UInt8)
    (h : closed t c op = true) (xs : Bytes) :
    (run t.rule 0 xs).2 = (run op 0 xs).2 ∧
    related t c (run t.rule 0 xs).1 (run op 0 xs).1 = true := by
  have h' := Bool.and_eq_true _ _ |>.mp h
  refine run_of_closed t.rule op (fun s r => related t c s r = true) ?_ 0 0 h'.1 xs
  intro s r rel b
  have atPair := (bytes_iff _).mp ((every_iff _ _).mp h'.2 s) r
  simp only [rel, ↓reduceIte] at atPair
  have atByte := (bytes_iff _).mp atPair b
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using atByte

inductive Verdict where
  | equal
  | different

def check (v : Verdict) (a : Abi) (image table cert : Bytes) : Bool :=
  match decode a image, readTable table with
  | some p, some t =>
    match v with
    | .equal =>
      match classes a t.last cert with
      | some c => closed t c (Register.step p)
      | none => false
    | .different =>
      match word a t.last cert with
      | some w => firstDiff t.rule (Register.step p) 0 0 w
      | none => false
  | _, _ => false

def Claim (v : Verdict) (a : Abi) (image table cert : Bytes) : Prop :=
  ∃ (p : List Register.Instruction) (t : Spec),
    decode a image = some p ∧ readTable table = some t ∧ Register.typed p = true ∧
    match v with
    | .equal =>
      ∃ c, classes a t.last cert = some c ∧ ∀ xs : Bytes,
        (run t.rule 0 xs).2 = (run (Register.step p) 0 xs).2 ∧
        related t c (run t.rule 0 xs).1 (run (Register.step p) 0 xs).1 = true
    | .different =>
      ∃ w, word a t.last cert = some w ∧ Distinguishes t.rule (Register.step p) 0 0 w

theorem sound (v : Verdict) (a : Abi) (image table cert : Bytes)
    (ok : check v a image table cert = true) : Claim v a image table cert := by
  unfold check at ok
  split at ok
  next p t code spec =>
    refine ⟨p,t,code,spec,decode_typed code,?_⟩
    cases v with
    | equal =>
      dsimp only at ok ⊢
      split at ok
      next c read => exact ⟨c,read,respect t c _ ok⟩
      next => contradiction
    | different =>
      dsimp only at ok ⊢
      split at ok
      next w read => exact ⟨w,read,diff_sound _ _ _ _ _ ok⟩
      next => contradiction
  next => contradiction

#print axioms sound
end Splendida.Observation
