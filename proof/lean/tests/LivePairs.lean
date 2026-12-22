import Splendida.Publication
import Splendida.LinePairs

/-! The Windows path in Emperor/languages/x86-64/fold/live/examples/replace.rs.
    These literals are data for the Lean ER01 and SF01 parsers. Keep one line
    per item for direct byte comparison with live/bench/proposals.rs. -/
namespace Splendida.Publication.LivePairs
open Traverse Representation LinePairs

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
local instance : NeZero Cursor.W64 := ⟨by decide⟩

-- policy(13,10), proposal(Windows,13,10,0/1), proposal(Windows,13,33,1)
private def generatedPolicy : Bytes := [0x46,0x54,0x30,0x31,0x01,0x0c,0x00,0x00,0x0d,0x01,0x00,0xff,0x00,0x00,0x09,0x00,0x00,0x0a,0x00,0x01,0x0c,0x00,0x00,0x0d,0x01,0x00,0xff,0x00,0x00]
private def generatedA : Bytes := [0x49,0x89,0xc9,0x45,0x0f,0xb6,0xd0,0x31,0xc0,0x85,0xd2,0x0f,0x84,0x28,0x00,0x00,0x00,0x45,0x0f,0xb6,0x01,0x45,0x89,0xc3,0x41,0x80,0xf8,0x0a,0x41,0x0f,0x94,0xc3,0x45,0x21,0xd3,0x44,0x01,0xd8,0x41,0x80,0xf8,0x0d,0x41,0x0f,0x94,0xc2,0x49,0xff,0xc1,0xff,0xca,0x0f,0x85,0xd8,0xff,0xff,0xff,0x49,0xc1,0xe2,0x20,0x4c,0x09,0xd0,0xc3]
private def generatedMapA : Bytes := [0x53,0x46,0x30,0x31,0x02,0x01,0x00,0x01]
private def generatedB : Bytes := [0x49,0x89,0xc9,0x45,0x0f,0xb6,0xd0,0x31,0xc0,0x85,0xd2,0x0f,0x84,0x30,0x00,0x00,0x00,0x45,0x0f,0xb6,0x01,0x41,0x80,0xf0,0x0a,0x41,0x80,0xf2,0xff,0x45,0x09,0xc2,0x41,0x80,0xfa,0x00,0x41,0x0f,0x94,0xc2,0x44,0x01,0xd0,0x41,0x80,0xf8,0x07,0x41,0x0f,0x94,0xc2,0x41,0xf6,0xda,0x49,0xff,0xc1,0xff,0xca,0x0f,0x85,0xd0,0xff,0xff,0xff,0x49,0xc1,0xe2,0x20,0x4c,0x09,0xd0,0xc3]
private def generatedMapB : Bytes := [0x53,0x46,0x30,0x31,0x02,0x01,0x00,0xff]
private def generatedWrong : Bytes := [0x49,0x89,0xc9,0x45,0x0f,0xb6,0xd0,0x31,0xc0,0x85,0xd2,0x0f,0x84,0x30,0x00,0x00,0x00,0x45,0x0f,0xb6,0x01,0x41,0x80,0xf0,0x21,0x41,0x80,0xf2,0xff,0x45,0x09,0xc2,0x41,0x80,0xfa,0x00,0x41,0x0f,0x94,0xc2,0x44,0x01,0xd0,0x41,0x80,0xf8,0x2c,0x41,0x0f,0x94,0xc2,0x41,0xf6,0xda,0x49,0xff,0xc1,0xff,0xca,0x0f,0x85,0xd0,0xff,0xff,0xff,0x49,0xc1,0xe2,0x20,0x4c,0x09,0xd0,0xc3]
private def generatedWrongMap : Bytes := [0x53,0x46,0x30,0x31,0x02,0x01,0x00,0xff]
private def beforeInput : Bytes := [0x72,0x65,0x63,0x6f,0x72,0x64,0x0d]
private def afterInput : Bytes := [0x0a,0x6e,0x65,0x78,0x74,0x0d,0x0a]

theorem literal_policy : readTable generatedPolicy = some receiver := parsed

private def prepare (image cert : Bytes) : Option (Body receiver) :=
  (RegisterSwitch.readPiece receiver .windows image cert []).map ofER

private def initial : Body receiver :=
  (prepare generatedA generatedMapA).get (by decide +kernel)

private def replacement : Body receiver :=
  (prepare generatedB generatedMapB).get (by decide +kernel)

private def start : Session receiver := ⟨⟨0, initial⟩, none, ⟨phase false, 0, 0⟩⟩
private def bad : Update receiver := ⟨0, prepare generatedWrong generatedWrongMap⟩
private def good : Update receiver := ⟨0, some replacement⟩

/-- The CR-! body decodes but fails the CR-LF policy. Neither accepted
    implementation passes with the other one's map. -/
theorem refusals :
    (RegisterImage.decode .windows generatedWrong).isSome = true ∧
    bad.candidate.isNone = true ∧
    (prepare generatedA generatedMapB).isNone = true ∧
    (prepare generatedB generatedMapA).isNone = true := by
  decide +kernel

theorem no_change (s : Slot receiver) : publish s bad = s := by
  have reject := Option.isNone_iff_eq_none.mp refusals.2.1
  simp [publish, reject]

/-- Copying the first raw byte into B loses one match. In the reverse
    direction the count looks correct even though the raw byte is invalid. -/
theorem raw_handoff :
    let a := (Fold.run initial.op 0 beforeInput).1
    let b := (Fold.run replacement.op 0 beforeInput).1
    a = 1 ∧ b = 255 ∧ Switch.recover replacement.encode a = none ∧
    Switch.recover initial.encode b = none ∧
    Fold.run replacement.op a afterInput = (0,1) ∧
    Fold.run replacement.op b afterInput = (0,2) ∧
    Fold.run initial.op b afterInput = (0,2) := by
  decide +kernel

private def demo (left right : Bytes) : List (Event receiver) :=
  [.pin left, .commit, .update bad, .update good, .pin right, .commit]

theorem before :
    let out := play start [.pin beforeInput, .commit, .update bad]
    out.1.active.gen = 0 ∧ out.1.stream.offset = 7 ∧
    out.1.stream.total = 0 ∧ out.1.stream.state = phase true := by
  decide +kernel

theorem after :
    let out := play start (demo beforeInput afterInput)
    out.2 = [(0,beforeInput),(1,afterInput)] ∧
    out.1.active.gen = 1 ∧ out.1.stream.offset = 14 ∧
    out.1.stream.total = 2 ∧ out.1.stream.state = phase false := by
  decide +kernel

/-- The demonstration transfers the CRLF state at every fitting split,
    including an empty prefix or suffix. -/
theorem any_split (left right : Bytes)
    (l : left.length < Cursor.W32) (r : right.length < Cursor.W32) :
    let out := play start (demo left right)
    out.2 = [(0,left),(1,right)] ∧
    out.1.stream.total = Fold.adjacentCRLF (left ++ right) := by
  let s := start.stream
  let mid := advance s left
  have count := Fold.count_le_length receiver.rule s.state left
  have ordered : mid.total ≤ mid.offset := Nat.add_le_add (Nat.le_refl 0) count
  have room : mid.offset + right.length < Cursor.W64 := by
    change 0 + left.length + right.length < Cursor.W64
    unfold Cursor.W32 Cursor.W64 at *
    omega
  have one : finish start.stream start.active left = some mid := by
    have fit : mid.offset < Cursor.W64 := by omega
    rw [finish_eq]
    exact if_pos ⟨l, fit, Nat.lt_of_le_of_lt ordered fit⟩
  have two : ∀ p : Slot receiver, finish mid p right = some (advance mid right) := by
    intro p
    rw [finish_eq]
    exact if_pos ⟨r, room, Nat.lt_of_le_of_lt
      (Nat.add_le_add ordered (Fold.count_le_length receiver.rule mid.state right)) room⟩
  have idle : start.pending = none := rfl
  have log : (play start (demo left right)).2 = [(0,left),(1,right)] := by
    simp only [demo, play, tick, idle, one, no_change, two]
    rfl
  refine ⟨log, ?_⟩
  have eq := (same_run start (demo left right) ⟨Nat.le_refl 0, by decide⟩).1
  rw [eq, log]
  simp [advance, start, Fold.run_encode _ _ _ meaning, Fold.run_crlf_false_count]

#print axioms literal_policy
#print axioms refusals
#print axioms no_change
#print axioms raw_handoff
#print axioms before
#print axioms after
#print axioms any_split
end Splendida.Publication.LivePairs
