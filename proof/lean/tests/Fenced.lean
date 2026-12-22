import Splendida.GroupedProof

/-! Direct tests of the branch reader, independent of the subsequent
    whole-image comparison. Use the widest group so both near-branch
    displacements exceed the signed byte range. -/
namespace FencedTests
open Splendida

private def packed := Packed.literalFor true .p32 .sysv
private def group := Grouped.codeFor true .sysv 8

example : packed.length = 69 ∧ group.length = 234 := by decide +kernel

example : LoadPlan.visits (Packed.plan .sysv) 3 = [20,20,20] := by decide
example : LoadPlan.visits (Grouped.plan true .sysv 8) 0 = [] := by decide
example : LoadPlan.visits (Grouped.plan true .sysv 8) 2 = [192,192] := by decide
example : LoadPlan.visits (Grouped.plan true .sysv 8) 16 = [25,25] := by decide
example : LoadPlan.visits (Grouped.plan true .sysv 8) 19 = [25,25,192,192,192] := by decide

-- Both original displacements bypass a newly inserted barrier or land early.
example : Packed.placed true .sysv (packed.set 16 0x29) = false := by decide +kernel
example : Packed.placed true .sysv (packed.set 54 0xe0) = false := by decide +kernel
example : Packed.placed true .sysv (packed.set 20 0x90) = false := by decide +kernel

-- Restore the old branch fields without removing either LFENCE.
example : Grouped.placed true .sysv 8 (group.set 21 0xa0) = false := by decide +kernel
example : Grouped.placed true .sysv 8 (group.set 184 0x60) = false := by decide +kernel
example : Grouped.placed true .sysv 8 (group.set 191 25) = false := by decide +kernel
example : Grouped.placed true .sysv 8 (group.set 219 0xe7) = false := by decide +kernel

example : Grouped.placed true .sysv 8 (group.set 25 0x90) = false := by decide +kernel
example : Grouped.placed true .sysv 8 (group.set 192 0x90) = false := by decide +kernel

-- A transfer must consume a matching P64F base even when the group is exact.
example : Grouped.frameFor true .sysv 8 (Packed.literal .p64 .sysv) group = false :=
  by decide +kernel

example : Grouped.frameFor true .sysv 8 packed group = false := by decide +kernel

example {base image table rows : Traverse.Bytes}
    (old : Packed.Receipt true .p64 .sysv base table rows)
    (new : Grouped.TransferFor true .sysv 8 base image) :
    Grouped.ClaimFor true .sysv 8 image table rows :=
  Grouped.apply_transferFor new old.1

end FencedTests
