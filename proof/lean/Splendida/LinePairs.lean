import Splendida.CheckedRun
import Splendida.Adjacent

/-! A receiver's interpretation of the specific FT01 policy in the example.
    The argument is uniform over programs, representations and lengths. -/
namespace Splendida.LinePairs
open Traverse Representation

def policy : Bytes := [0x46,0x54,0x30,0x31,0x01,0x0c,0x00,0x00,0x0d,0x01,0x00,0xff,0x00,0x00,0x09,0x00,0x00,0x0a,0x00,0x01,0x0c,0x00,0x00,0x0d,0x01,0x00,0xff,0x00,0x00]
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
def receiver := (readTable policy).get (by decide +kernel)

theorem parsed : readTable policy = some receiver := by
  exact (Option.some_get _).symm

def phase (p : Bool) : State receiver :=
  if p then ⟨1, by decide +kernel⟩ else ⟨0, by decide +kernel⟩

theorem meaning : Fold.Agrees Fold.crlf receiver.rule phase := by
  intro s
  have h : allBytes (fun x =>
      decide (receiver.rule (phase s) x =
        (phase (Fold.crlf s x).1, (Fold.crlf s x).2))) = true := by
    cases s <;> decide +kernel
  exact fun b => of_decide_eq_true ((bytes_iff _).mp h b)

/-- A successful check against the literal policy implies the adjacent
    pair count with no prior CR. The state encoding can differ by program. -/
theorem count {a : Abi} {image cert : Bytes}
    (ok : check a image policy cert = true)
    (mem : Nat → UInt8) (base len : Nat)
    (fit : base + len % Cursor.W32 ≤ Cursor.W64) :
    ∃ p d, decode a image = some p ∧
      Cursor.run (Register.step p) mem base len 0 = some d ∧
      d.count = Fold.adjacentCRLF (Cursor.slice mem base 0 (len % Cursor.W32)) := by
  obtain ⟨p,t,e,im,r,_,_,z,_,_,go⟩ := CheckedRun.sound a image policy cert ok
  rw [parsed] at r
  cases r
  obtain ⟨d,ran,_,_,_,_,cnt,_⟩ := go mem base len (phase false) fit
  have seed : e (phase false) = 0 := z
  rw [seed] at ran
  refine ⟨p,d,im,ran,?_⟩
  rw [cnt, Fold.run_encode _ _ _ meaning, Fold.run_crlf_false_count]

#print axioms count
end Splendida.LinePairs
