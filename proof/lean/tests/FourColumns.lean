import Splendida.FourColumns
import Splendida.FirstFault

namespace Splendida.FourColumns.Tests
open Traverse RegisterImage Representation

-- The sixteen active cells of the existing FT01 interlock example.
private def cells (q x : Fin 4) : Fin 5 :=
  (#[0,1,2,4, 1,4,3,0, 2,3,4,0, 3,4,4,0] : Array (Fin 5))[4*q.val+x.val]'(by
    change 4*q.val+x.val < 16
    omega)

private def bits := 0x0e03050f
private def data := 0x030132d4

theorem fields : Layout cells bits data :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def op := RegisterRule.step (rules bits data)

example : op 0 2 = (2,false) := by rw [op, execute]; decide +kernel
example : op 3 63 = (255,true) := by rw [op, execute]; decide +kernel
example : op 3 255 = (255,true) := by rw [op, execute]; decide +kernel
example : op 255 0 = (255,false) := by rw [op, execute]; decide +kernel
example : Fold.run op (encode 0) [1,2,3,63,0,255] = (255,1) := by
  rw [op, FourColumns.run fields]
  decide +kernel

-- An incorrect Window bit or successor nibble independently changes a result.
example : RegisterRule.step (rules (bits-1) data) 0 0 = (255,true) := by
  rw [execute]; decide +kernel
example : RegisterRule.step (rules bits (data+1)) 0 0 = (1,false) := by
  rw [execute]; decide +kernel

-- One literal 179-byte body, with a single periodic bank and a 4-byte Window.
private def body : Bytes :=
  [0x41,0xbb,0,0,0,0,0x41,0x80,0xf8,0,0x48,0xb9,0x40,0xc8,0x40,0xc8,0x40,0xc8,0x40,0xc8,
   0x4c,0x0f,0x43,0xd9,0x44,0x89,0xc1,0xc1,0xe1,2,0x49,0xd3,0xeb,0x41,0x83,0xe3,15,
   0x44,0x89,0xc1,0x81,0xe9,0,0,0,0,0x81,0xf9,4,0,0,0,0x45,0x19,0xc0,0x41,0x81,0xe0,
   15,5,3,14,0xc1,0xe9,0,0xc1,0xe1,3,0x41,0xd3,0xe8,0x44,0x89,0xd1,0x83,0xe1,7,
   0x41,0x0f,0xa3,0xc8,0x41,0x0f,0x93,0xc0,0x45,0x0f,0xb6,0xc0,
   0x45,0x09,0xda,0x41,0xf6,0xd8,0x45,0x39,0xc2,0x41,0x0f,0x92,0xc3,0x44,0x01,0xd8,
   0x41,0x80,0xfa,7,0x41,0x0f,0x97,0xc3,0x41,0xf6,0xdb,0x41,0x80,0xe3,15,0x41,0x80,0xf3,3,
   0x44,0x89,0xd1,0xc1,0xe1,2,0x41,0xba,0xd4,0x32,1,3,0x41,0xd3,0xea,0x41,0x83,0xe2,15,
   0x45,0x21,0xda,0x41,0x80,0xfa,7,0x41,0x0f,0x97,0xc3,0x45,0x31,0xda,
   0x44,0x89,0xd1,0xc1,0xe1,2,0x41,0xba,0x10,0x32,0x32,0,0x41,0xd3,0xea,0x41,0x83,0xe2,15,
   0x45,0x09,0xc2]

private def cert (a : Abi) : Bytes :=
  [83,70,48,49,if a = .sysv then 1 else 2,4,0,1,2,3,255]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

example : body.length = 179 := by decide
theorem decoded (a : Abi) : RegisterImage.decode a (envelope a body) = some (rules bits data) := by
  cases a <;> rfl

private def parsed := ((rows 5 5 (FirstFault.interlock.drop 5)).getD (source cells,[])).1
private def mapped := (takeMap 5 [0,1,2,3,255]).getD encode

-- Check the four active symbols, then use the actual run endpoints for all others.
private theorem parsed_source : parsed = source cells := by
  funext q x
  by_cases h : x.toNat < 4
  · have active : ∀ a : Fin 5, ∀ i : Fin 4,
        parsed a (UInt8.ofNat i.val) = source cells a (UInt8.ofNat i.val) := by decide +kernel
    simpa only [UInt8.ofNat_toNat] using active q ⟨x.toNat,h⟩
  have h0 : ¬ x ≤ 0 := by simp [UInt8.le_iff_toNat_le]; omega
  have h1 : ¬ x ≤ 1 := by simp [UInt8.le_iff_toNat_le]; omega
  have h2 : ¬ x ≤ 2 := by simp [UInt8.le_iff_toNat_le]; omega
  have h3 : ¬ x ≤ 3 := by simp [UInt8.le_iff_toNat_le]; omega
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · change (if x ≤ 0 then (0,false) else if x ≤ 1 then (1,false) else
      if x ≤ 2 then (2,false) else (4,true)) = source cells 0 x
    simp [source,h,h0,h1,h2]
  · change (if x ≤ 0 then (1,false) else if x ≤ 1 then (4,true) else
      if x ≤ 2 then (3,false) else if x ≤ 3 then (0,false) else (4,true)) = source cells 1 x
    simp [source,h,h0,h1,h2,h3]
  · change (if x ≤ 0 then (2,false) else if x ≤ 1 then (3,false) else
      if x ≤ 2 then (4,true) else if x ≤ 3 then (0,false) else (4,true)) = source cells 2 x
    simp [source,h,h0,h1,h2,h3]
  · change (if x ≤ 0 then (3,false) else if x ≤ 2 then (4,true) else
      if x ≤ 3 then (0,false) else (4,true)) = source cells 3 x
    simp [source,h,h0,h2,h3,show (3 : Fin 5).val < 4 by decide]
  · rfl

private theorem table_read : readTable FirstFault.interlock = some ⟨4,source cells⟩ := by
  have ft : readTable FirstFault.interlock = some ⟨4,parsed⟩ := rfl
  rw [ft, parsed_source]

private theorem map_read (a : Abi) : mapFor a 4 (cert a) = some encode := by
  have sf : mapFor a 4 (cert a) = some mapped := by cases a <;> rfl
  have repr : ∀ q : Fin 5, mapped q = encode q := by decide +kernel
  rw [sf, show mapped = encode from funext repr]

theorem checked_inputs (a : Abi) :
    RegisterImage.decode a (envelope a body) = some (rules bits data) ∧
    readTable FirstFault.interlock = some ⟨4,source cells⟩ ∧
    mapFor a 4 (cert a) = some encode ∧
    Representation.conforms ⟨4,source cells⟩ encode op = true :=
  ⟨decoded a, table_read, map_read a, FourColumns.conforms fields⟩

#print axioms checked_inputs
end Splendida.FourColumns.Tests
