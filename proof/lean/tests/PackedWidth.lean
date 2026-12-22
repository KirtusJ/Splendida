import Splendida.PackedWidth

namespace Splendida.PackedWidth.Tests
open Traverse RegisterWidth

-- All 256 rows are equal. The first transition is 0 → 7 with a carry.
-- The next one selects the highest field, 7 → 1 with another carry.
private def table : Bytes :=
  [70,84,48,49,7, 255,7,1, 255,1,0, 255,2,0, 255,3,0,
   255,4,0, 255,5,0, 255,6,0, 255,1,1]
private def rows32 : Bytes := (List.replicate 256 [0x1f,0x32,0x54,0x96]).flatten
private def rows64 : Bytes :=
  (List.replicate 256 [0x78,0x08,0x10,0x18,0x20,0x28,0x30,0x48]).flatten

private def p32 := Packed.literal .p32 .sysv
private def p64 := Packed.literalFor true .p64 .windows
private def gb := Grouped.codeFor true .windows 8

section Rows
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem checked32 : Packed.check .p32 .sysv p32 table rows32 = true := by decide +kernel
theorem checked64 : Packed.checkFor true .p64 .windows p64 table rows64 = true := by decide +kernel
theorem transferred : Grouped.frameFor true .windows 8 p64 gb = true := by decide +kernel

example : Packed.checkFor true .p64 .windows p64 table (rows64.set 0 0x79) = false :=
  by decide +kernel
end Rows

example : ∃ t, Representation.readTable table = some t ∧ Implements (.scalar .p32) t rows32 :=
  scalar (Packed.sound _ _ _ _ _ checked32)
example : ∃ t, Representation.readTable table = some t ∧ Implements (.scalar .p64) t rows64 :=
  scalar (Packed.replay _ _ _ _ _ _ checked64).1
example : ∃ t, Representation.readTable table = some t ∧ Implements .grouped t rows64 :=
  grouped (Grouped.apply_transferFor (Grouped.transferFor _ _ _ _ _ transferred)
    (Packed.replay _ _ _ _ _ _ checked64).1)

-- The last row ends exactly at the address-space boundary.
private def a32 : Lane := 0xfffffffffffffc00
private def a64 : Lane := 0xfffffffffffff800
private def m32 (a : Nat) : UInt8 := UInt8.ofNat (0x9654321f >>> (8 * (a % 4)))
private def m64 (a : Nat) : UInt8 := UInt8.ofNat (0x4830282018100878 >>> (8 * (a % 8)))
private def dirty : CPU := ⟨0xffffffffffffff00,0xffffffffffffffff,0xaaaaaaaa00000000⟩

example : address .p32 a32 255 = 0xfffffffffffffffc := by decide +kernel
example : address .p64 a64 255 = 0xfffffffffffffff8 := by decide +kernel
example : tick (.scalar .p32) m32 a32 dirty 255 =
    ⟨0x5950c87c,0x9654321f,1⟩ := by decide +kernel
example : tick (.scalar .p64) m64 a64 dirty 255 =
    ⟨0x18100878,0x4830282018100878,1⟩ := by decide +kernel
example : tick .grouped m64 a64 dirty 255 =
    ⟨0x4830282018100878,255,1⟩ := by decide +kernel
example : (tick .grouped m64 a64 { dirty with rax := 0xffffffff } 255).rax = 0 :=
  by decide +kernel

example : count (.scalar .p32) 0x5950c87c = 28 := by decide +kernel
example : count (.scalar .p64) 0x18100878 = 56 := by decide +kernel
example : count .grouped 0x4830282018100878 = 56 := by decide +kernel
example : run (.scalar .p32) m32 a32 dirty.rcx dirty.r8 [255,255] = 0x100000002 :=
  by decide +kernel
example : run (.scalar .p64) m64 a64 dirty.rcx dirty.r8 [255,255] = 0x100000002 :=
  by decide +kernel
example : run .grouped m64 a64 dirty.rcx dirty.r8 [255,255] = 0x100000002 :=
  by decide +kernel

-- Seed 8 is outside the policy. Only the scalar zero-trip path skips the mask.
example : run (.scalar .p32) m32 a32 0xffffffffffffff07 0 [] = 0x700000000 := by decide +kernel
example : run .grouped m64 a64 0xffffffffffffff07 0 [] = 0x700000000 := by decide +kernel
example : run (.scalar .p64) m64 a64 8 0 [] = 0x800000000 := by decide +kernel
example : run .grouped m64 a64 8 0 [] = 0 := by decide +kernel

#print axioms checked32
#print axioms checked64
#print axioms transferred
end Splendida.PackedWidth.Tests
