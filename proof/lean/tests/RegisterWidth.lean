import Splendida.RegisterWidthLoop

/-! These byte strings are data for the Lean parsers. No native execution. -/
namespace Splendida.RegisterWidth.Tests
open Register

private def dirty : File Lane
  | .input => 0xfeed000000000100
  | .state => 0
  | .temp => 0xffffffffffffff00

-- Distinguish byte writes from dword writes outside the live-lane invariant.
-- Register comparisons see bit 8. Immediate comparisons do not.
example : value dirty .input (.logic .disj .input (.lit 0)) =
    0xfeed000000000100 := by decide +kernel
example : value dirty .input (.logic .disj .input (.reg .state)) =
    0x100 := by decide +kernel
example : value dirty .temp (.test .eq .input (.reg .state)) =
    0xffffffffffffff00 := by decide +kernel
example : value dirty .temp (.test .eq .input (.lit 0)) =
    0xffffffffffffff01 := by decide +kernel
example : value dirty .input (.neg .input) = dirty .input := by decide +kernel

-- A partial register write cannot be the first definition of R11.
private def zeroTest : Traverse.Bytes :=
  [0x41,0x80,0xf8,0, 0x41,0x0f,0x94,0xc3, 0x44,0x01,0xd8]
private def zeros := Traverse.frame .sysv ([0x45,0x89,0xc3] ++ zeroTest)
private def cert (abi : UInt8) : Traverse.Bytes := [83,70,48,49,abi,0,0]

example : Traverse.decode .sysv (Traverse.frame .sysv zeroTest) = none := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem zero_policy :
    Representation.check .sysv zeros [70,84,48,49,0, 0,0,1, 255,0,0] (cert 1) = true :=
  by decide +kernel

-- The last nibble uses a masked shift of 60 in R11 and 28 in R10D.
example : ER.bankWord [(0,0xf000000000000000)] 255 =
    0xf000000000000000 := by decide +kernel
example : ER.bank [(0,0xf000000000000000)] 255 = 15 := by decide +kernel
example : ER.replaceState 0xf0000000 255 = 15 := by decide +kernel

-- SETB has written the low byte, but MOVZX has not run yet.
example : ER.beforeMovzx 252 4 0 0x810442a5 false 252 0 =
    0x81044201 := by decide +kernel
example : ER.window 252 4 0 0x810442a5 false 252 0 = 1 := by decide +kernel
example : ER.diff 252 251 = 0xffffffff := by decide +kernel
example : ER.window 252 4 0 0xffffffff false 251 0 = 0 := by decide +kernel
example : ER.window 252 4 0 0xffffffff true 251 0 = 1 := by decide +kernel
example : ER.window 0 256 6 0x80000000 false 255 255 = 1 := by decide +kernel

-- Same Windows body as tests/register.rs at d = 0, invert = false.
private def compound (cut : UInt8) (word subst : Traverse.Bytes) : Traverse.Bytes :=
  [0x41,0xbb,0,0,0,0, 0x41,0x80,0xf8,cut, 0x48,0xb9] ++ word ++
  [0x4c,0x0f,0x43,0xd9, 0x44,0x89,0xc1, 0xc1,0xe1,2, 0x49,0xd3,0xeb, 0x41,0x83,0xe3,15,
   0x44,0x89,0xc1,0x81,0xe9,252,0,0,0, 0x81,0xf9,4,0,0,0,
   0x45,0x19,0xc0, 0x41,0x81,0xe0,0xa5,0x42,4,0x81, 0xc1,0xe9,0, 0xc1,0xe1,3,
   0x41,0xd3,0xe8, 0x44,0x89,0xd1, 0x83,0xe1,7, 0x41,0x0f,0xa3,0xc8, 0x41,0x0f,0x92,
   0xc0,0x45,0x0f,0xb6,0xc0, 0x44,0x01,0xc0,
   0x44,0x89,0xd1, 0xc1,0xe1,2, 0x41,0xba] ++ subst ++
  [0x41,0xd3,0xea, 0x41,0x83,0xe2,15, 0x45,0x31,0xda]

private def rotating :=
  compound 128 [0x10,0x32,0x54,0x76,0x10,0x32,0x54,0x76] [0x21,0x43,0x65,7]

private def ops : List ER.Op :=
  [.bank [(128,0x7654321076543210)], .window 252 4 0 0x810442a5 false,
   .base (.emit .input), .replaceState 0x07654321,
   .base (.put .state (.logic .xor .state (.reg .temp)))]

private def win := RegisterImage.envelope .windows

theorem exact_fields : ER.decode .windows (win rotating) = some ops := by decide +kernel

-- Change the width, shift, or final byte of MOVZX without changing the envelope.
example : ER.decode .windows (win (rotating.set (37+11) 5)) = none := by decide +kernel
example : ER.decode .windows (win (rotating.set (37+27) 7)) = none := by decide +kernel
example : ER.decode .windows (win (rotating.set (37+51) 0xc1)) = none := by decide +kernel
example : ER.decode .sysv (win rotating) = none := by decide +kernel

-- A one-state variant uses the selected 15 to cancel the substituted 15.
-- The low bit of the window mask is set at 252 and 255 only.
private def single := win (compound 0 (List.replicate 8 255) [15,0,0,0])

set_option maxHeartbeats 4000000 in
theorem window_policy :
    RegisterProof.check .windows single
      [70,84,48,49,0, 251,0,0, 252,0,1, 254,0,0, 255,0,1] (cert 2) = true :=
  by decide +kernel

-- Old high argument bits are irrelevant. Start at state 7 and traverse
-- [252,255]. The states are 7,4,2 and the events are 1,0. Only the final
-- pointer wraps, and the packed result carries exactly one event.
private def observe (mode : Loop.Mode) (n : Lane) :=
  let body := match mode with
    | .indexed => (Traverse.decode .sysv zeros).map execute
    | .countdown => (ER.decode .windows (win rotating)).map ER.execute
  do
    let f ← body
    let c ← Loop.run mode f (fun a => if a = 0xfffffffffffffffe then 252 else 255)
      0xfffffffffffffffe n 0xffffffffffffff07 dirty
    return (c.r9, c.edx, finish c.cpu, c.trace)

example : observe .countdown 0xaaaaaaaa00000002 =
    some (0,0,0x200000001,[0xfffffffffffffffe,0xffffffffffffffff]) := by decide +kernel
example : observe .indexed 0xaaaaaaaa00000002 =
    some (2,2,0x700000000,[0xfffffffffffffffe,0xffffffffffffffff]) := by decide +kernel
example : observe .countdown 0xaaaaaaaa00000000 =
    some (0xfffffffffffffffe,0,0x700000000,[]) := by decide +kernel
example : observe .indexed 0xaaaaaaaa00000000 = some (0,0,0x700000000,[]) :=
  by decide +kernel

#print axioms zero_policy
#print axioms window_policy
#print axioms exact_fields
end Splendida.RegisterWidth.Tests
