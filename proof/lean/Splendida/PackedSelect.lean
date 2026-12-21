import Splendida.Select
import Splendida.PackedProof

/-! Discharge the abstract probe premise with the modeled P32 and P64
leaf. Decode the returned word, never the ideal specification's state. -/
namespace Splendida.Packed
open Representation Cursor Traverse

def decode (t : Spec) (word : Nat) : Option (State t × Nat) :=
  if h : word / W32 < t.last.toNat+1 then
    some (⟨word / W32,h⟩,word % W32)
  else none

def probe (l : Layout) (t : Spec) (mem : Nat → UInt8) (tablePtr : Nat) :
    Select.Probe (State t) :=
  fun s ptr n =>
    (Countdown.run (step l mem tablePtr) mem ptr n (init l s.val)).bind
      fun d => decode t (result l d.st d.count)

/-- Supply all successful probes from the same immutable table. -/
theorem exact_probe {l : Layout} {t : Spec} {data : Bytes} (ok : Executes l t data)
    (mem : Nat → UInt8) (tablePtr : Nat)
    (fit : tablePtr + bytes l ≤ W64) (content : slice mem tablePtr 0 (bytes l) = data) :
    Select.Exact t.rule mem (probe l t mem tablePtr) := by
  intro s p n len addr
  have eq := Nat.mod_eq_of_lt len
  have statement := ok mem p n tablePtr s
  dsimp only at statement
  rw [eq] at statement
  obtain ⟨d,ran,_,_,_,_,_,_,_,_,lo,hi,_⟩ := statement addr fit content
  simp only [probe, ran, Option.bind, decode, hi, lo]
  rw [dif_pos (Fold.run t.rule s (slice mem p 0 n)).1.isLt]

/-- Relative offsets and logical work for an exact receiver and a fixed ABI. -/
def Locations (l : Layout) (a : Abi) (image table data : Bytes) : Prop :=
    image = literal l a ∧
    ∃ t, readTable table = some t ∧
    ∀ (mem : Nat → UInt8) (tablePtr : Nat), tablePtr + bytes l ≤ W64 →
      slice mem tablePtr 0 (bytes l) = data →
    ∀ (s : State t) (p n k depth : Nat), n < W32 → p+n ≤ W64 → n ≤ 2^depth →
    ∃ ans, Select.search (probe l t mem tablePtr) (depth+1) s p n k = some ans ∧
      ans.atByte = (Select.offsets t.rule s (slice mem p 0 n))[k]? ∧
      ans.bytes ≤ n ∧ ans.calls ≤ depth+1 ∧ ans.calls ≤ ans.bytes

/-- Existing evidence of the packed claim already suffices. -/
theorem select_from_claim (l : Layout) (a : Abi) (image table data : Bytes)
    (ok : Claim l a image table data) : Locations l a image table data := by
  obtain ⟨t,read,_,code,_,_,exec⟩ := ok
  refine ⟨code,t,read,?_⟩
  intro mem tablePtr fit content s p n k depth len addr cap
  exact Select.correct (exact_probe exec mem tablePtr fit content) depth s p n k len addr cap

/-- From exact byte acceptance to locating events, for every initial state,
    address and ordinal, including queries beyond the end. -/
theorem select_sound (l : Layout) (a : Abi) (image table data : Bytes)
    (ok : check l a image table data = true) :
    Locations l a image table data :=
  select_from_claim _ _ _ _ _ (sound _ _ _ _ _ ok)

#print axioms select_from_claim
#print axioms select_sound
end Splendida.Packed
