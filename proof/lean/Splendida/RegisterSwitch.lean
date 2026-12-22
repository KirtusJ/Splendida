import Splendida.Switch
import Splendida.RegisterProof

/-! Switching ER01 programs at chunk boundaries. A piece may change
    ABI, instruction body and byte encoding. The decoded table stays
    fixed. The caller supplies a valid logical state and serializes chunks.
    The final exact-count bound assumes a zero initial count. -/
namespace Splendida.RegisterSwitch
open Representation Traverse

structure Piece (t : Spec) where
  abi : Abi
  image : Bytes
  cert : Bytes
  input : Bytes
  program : List RegisterRule.Rule
  encode : State t → UInt8
  parsed : RegisterImage.decode abi image = some program
  bound : mapFor abi t.last cert = some encode
  ready : conforms t encode (RegisterRule.step program) = true

def readPiece (t : Spec) (a : Abi) (image cert input : Bytes) : Option (Piece t) :=
  match hp : RegisterImage.decode a image with
  | none => none
  | some program =>
    match he : mapFor a t.last cert with
    | none => none
    | some e =>
      if h : conforms t e (RegisterRule.step program) = true then
        some ⟨a, image, cert, input, program, e, hp, he, h⟩
      else none

theorem accepts (t : Spec) (a : Abi) (image table cert input : Bytes)
    (same : readTable table = some t) :
    (readPiece t a image cert input).isSome = RegisterProof.check a image table cert := by
  unfold RegisterProof.check
  rw [same]
  unfold readPiece
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Only states in the old code's image can be transferred. -/
def transfer {t : Spec} (p q : Piece t) (b : UInt8) : Option UInt8 :=
  (Switch.recover p.encode b).map q.encode

theorem transfer_encoded {t : Spec} (p q : Piece t) (s : State t) :
    transfer p q (p.encode s) = some (q.encode s) := by
  obtain ⟨_,inj,_⟩ := agreement t p.encode (RegisterRule.step p.program) p.ready
  simp [transfer, Switch.recover_encode p.encode inj]

/-- A machine word accumulates pulse counts after each piece. -/
def collect {t : Spec} : List (Piece t) → State t → UInt32 → Option (State t × UInt32)
  | [], s, n => some (s,n)
  | p :: ps, s, n => do
    let out := Fold.run (RegisterRule.step p.program) (p.encode s) p.input
    let s' ← Switch.recover p.encode out.1
    collect ps s' (n + UInt32.ofNat out.2)

/-- No size bound is needed for modular counts. -/
theorem same_run (t : Spec) (ps : List (Piece t)) (s : State t) (n : UInt32) :
    collect ps s n =
    some ((Fold.run t.rule s (ps.flatMap Piece.input)).1,
      n + UInt32.ofNat (Fold.run t.rule s (ps.flatMap Piece.input)).2) := by
  induction ps generalizing s n with
  | nil => simp [collect, Fold.run]
  | cons p ps ih =>
    obtain ⟨_,inj,ag⟩ := agreement t p.encode (RegisterRule.step p.program) p.ready
    simp [collect, Fold.run_encode t.rule (RegisterRule.step p.program) p.encode ag,
      Switch.recover_encode p.encode inj, ih, Fold.run_append, UInt32.ofNat_add, UInt32.add_assoc]

/-- A file-length bound and a separate bound on repetitions imply
    the returned count is the mathematical count, even across switches.
    The byte budget must cover all chunks, including repeated bytes.
    The concrete caps are for a 32 KiB file and five-digit repeat count. -/
theorem exact_count (t : Spec) (ps : List (Piece t)) (s : State t)
    (bytes copies : Nat) (file : bytes ≤ 32768) (shell : copies ≤ 99999)
    (budget : (ps.flatMap Piece.input).length ≤ bytes * copies) :
    (collect ps s 0).map (fun p => (p.1,p.2.toNat)) =
      some (Fold.run t.rule s (ps.flatMap Piece.input)) := by
  have cap := Nat.le_trans (Fold.count_le_length t.rule s (ps.flatMap Piece.input))
    (Nat.le_trans budget (Nat.mul_le_mul file shell))
  have fit : (Fold.run t.rule s (ps.flatMap Piece.input)).2 < 2^32 := by omega
  simp [same_run, UInt32.toNat_ofNat, Nat.mod_eq_of_lt fit]

#print axioms accepts
#print axioms transfer_encoded
#print axioms same_run
#print axioms exact_count
end Splendida.RegisterSwitch
