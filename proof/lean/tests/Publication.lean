import Splendida.Publication
import Splendida.LinePairs

/-! Both Windows images are literal data for Lean's parsers. -/
namespace Splendida.Publication.Tests
open Representation Traverse LinePairs

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
local instance : NeZero Cursor.W64 := ⟨by decide⟩

-- The pair and mask instruction bodies from examples/fold, with an ER01
-- envelope for the replacement. The two maps disagree on a pending CR.
private def pair : Bytes := frame .windows
  [0x45,0x89,0xc3, 0x41,0x80,0xfb,10, 0x41,0x0f,0x94,0xc3,
   0x45,0x21,0xd3, 0x44,0x01,0xd8, 0x41,0x80,0xf8,13, 0x41,0x0f,0x94,0xc2]

private def mask : Bytes := RegisterImage.envelope .windows
  [0x45,0x89,0xd3, 0x41,0x80,0xf0,10, 0x41,0x80,0xf8,1, 0x41,0x0f,0x92,0xc2,
   0x45,0x21,0xda, 0x44,0x01,0xd0, 0x41,0x80,0xf8,7, 0x41,0x0f,0x94,0xc2, 0x41,0xf6,0xda]

private def cert (pending : UInt8) : Bytes := [83,70,48,49,2,1,0,pending]

private def old : Body receiver := ofEF
  ((Switch.readPiece receiver .windows pair (cert 1) []).get (by decide +kernel))

private def fresh : Body receiver := ofER
  ((RegisterSwitch.readPiece receiver .windows mask (cert 255) []).get (by decide +kernel))

theorem wrong_certificate :
    (RegisterSwitch.readPiece receiver .windows mask (cert 1) []).isNone = true := by
  decide +kernel

theorem wrong_decoder :
    let raw := (Fold.run old.op (old.encode (phase false)) [13]).1
    raw = 1 ∧ fresh.encode (phase true) = 255 ∧
    Switch.recover old.encode raw = some (phase true) ∧
    Switch.recover fresh.encode raw = none := by
  decide +kernel

private def start : Session receiver :=
  ⟨⟨0, old⟩, none, ⟨phase false, 0, 0⟩⟩

private def race : List (Event receiver) := [
  .pin [13], .update ⟨0, some fresh⟩, .update ⟨0, some old⟩, .pin [42], .commit,
  .pin [10,13], .update ⟨1, none⟩, .commit, .pin [42], .abort, .commit,
  .pin [], .commit, .pin [10], .update ⟨1, some old⟩, .commit]

/-- Reinstalling the first image creates generation two. A stale writer,
    a busy pin, a refused update and an aborted call contribute no bytes. -/
theorem crossings :
    let out := play start race
    out.1.active.gen = 2 ∧ out.1.pending.isNone = true ∧
    out.2 = [(0,[13]), (1,[10,13]), (1,[]), (1,[10])] ∧
    out.1.stream.state = phase false ∧ out.1.stream.offset = 4 ∧
    out.1.stream.total = 2 := by
  decide +kernel

theorem max_generation :
    let last : Slot receiver := ⟨18446744073709551615, old⟩
    publish last ⟨last.gen, some fresh⟩ = last :=
  exhausted _ _ (by decide +kernel)

theorem full_stream :
    let m : Session receiver := ⟨start.active, none, ⟨phase true, 18446744073709551615, 1⟩⟩
    let out := play m [.pin [10], .commit, .pin [], .commit]
    out.2 = [(0,[])] ∧ out.1.stream.state = phase true ∧
    out.1.stream.offset = 18446744073709551615 ∧ out.1.stream.total = 1 := by
  decide +kernel

/-- A statement about the literal policy for all schedules, independently
    of the two particular images chosen above. -/
theorem adjacent (live : Slot receiver) (es : List (Event receiver)) :
    let out := play ⟨live, none, ⟨phase false, 0, 0⟩⟩ es
    out.1.stream.total = Fold.adjacentCRLF (out.2.flatMap Prod.snd) := by
  dsimp only
  have eq := (same_run ⟨live, none, ⟨phase false, 0, 0⟩⟩ es
    ⟨Nat.le_refl _, show 0 < Cursor.W64 by decide⟩).1
  rw [eq]
  simp [advance, Fold.run_encode _ _ _ meaning, Fold.run_crlf_false_count]

#print axioms wrong_certificate
#print axioms wrong_decoder
#print axioms crossings
#print axioms max_generation
#print axioms full_stream
#print axioms adjacent
end Splendida.Publication.Tests
