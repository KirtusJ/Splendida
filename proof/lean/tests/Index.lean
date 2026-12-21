import Splendida.ReplayIndex
/-! The four classes of the JSON member example. This test checks the
    literal table, then emits the exact test fixture for binary comparison. -/

namespace MemberTest
open Splendida Splendida.Traverse Splendida.ReplayIndex

def source : Bytes :=
  [70,84,48,49,2, 33,0,0, 34,1,0, 57,0,0, 58,0,1, 255,0,0,
   33,1,0, 34,0,0, 91,1,0, 92,2,0, 255,1,0, 255,1,0]

def cls (b : UInt8) : UInt8 :=
  if b = 34 then 1 else if b = 58 then 2 else if b = 92 then 3 else 0

def cells (b : UInt8) : UInt8 :=
  if b = 2 then 1 else if b = 19 then 32 else
  if b = 1 ∨ b = 16 ∨ b = 18 ∨ (32 ≤ b ∧ b ≤ 35) then 16 else 0

def layout : Layout := ⟨cls, cells⟩

set_option maxHeartbeats 6000000 in
theorem literal : Claim source layout := sound source layout (by decide +kernel)

-- Omitting the colon event still preserves successor states.
def lost : Layout := ⟨cls, fun b => if b = 2 then 0 else cells b⟩
example : check source lost = false := by decide +kernel

-- Merging backslash with ordinary data loses the escape phase.
def merged : Layout := ⟨fun b => if b = 92 then 0 else cls b, cells⟩
example : check source merged = false := by decide +kernel

def image (f : UInt8 → UInt8) := (List.range 256).map fun i => f (UInt8.ofNat i)
def testData := source ++ image layout.cls ++ image layout.cells
end MemberTest

def main : IO Unit := do
  let out ← IO.getStdout
  out.write ⟨MemberTest.testData.toArray⟩
  out.flush
