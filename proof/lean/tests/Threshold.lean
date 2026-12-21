import Splendida.ThresholdStep

namespace Splendida.Threshold.Tests

/-- Compare the BitVec difference with a second expression. Place the
    modulus bias before Nat subtraction or a borrow would saturate to 0. -/
theorem self_bias (w : Work) :
    (sbbSelf w).toNat =
      ((low w.rax).toNat + 2^32 - (low w.rax).toNat -
        (if w.cf then 1 else 0)) % (2^32) := by
  rw [Nat.add_sub_cancel_left]
  cases h : w.cf <;> simp only [sbbSelf, h, BitVec.sub_self] <;> decide

theorem maskResult (w : Work) :
    (next .neg (next .sbb
      ⟨w,0,0,0,fun _ => 0,0,0,fun _ => 0⟩)).work.rax =
        (if w.cf then 1 else 0) := by
  cases h : w.cf <;> simp [next, sbbSelf, h, unsigned, low] <;> rfl

def start (old x y : Wide) : CPU :=
  ⟨⟨old,true,false⟩,x,y,7,fun _ => 0,32,500,fun _ => 41⟩

def result (fuel : Nat) (code : Bytes) (s : CPU) : Option (Wide × Wide × Wide × Wide × Wide) :=
  (execute fuel code s).map fun z =>
    (z.2.work.rax, z.2.di, z.2.dx, z.2.sp, z.2.pc)

-- W13, W15. Conditional byte write without clear, mask without negation.
example : result 4 [0x83,0xff,11,0x0f,0x92,0xc0,0xc3] (start 256 10 11) =
    some (257,10,7,40,41) := by decide
example : result 4 [0x83,0xff,11,0x19,0xc0,0xc3] (start 0 10 11) =
    some (4294967295,10,7,40,41) := by decide

-- W11 against W03 at 10. The first input is the cutoff for W11.
example : assess .sysv 10 [0x31,0xc0,0x83,0xff,10,0x0f,0x92,0xc0,0xc3] =
    .mismatch 10 false true := by decide
example : assess .sysv 10 [0x31,0xc0,0x83,0xff,10,0x0f,0x96,0xc0,0xc3] =
    .accepts := by decide
example : assess .sysv 10 [0x31,0xc0,0x83,0xff,11,0x0f,0x96,0xc0,0xc3] =
    .mismatch 11 true false := by decide

-- X05 and X06 at 256. Only the short immediate sign-extends from 80h.
example : result 4 [0x31,0xc0,0x83,0xff,0x80,0x0f,0x92,0xc0,0xc3] (start 0 256 0) =
    some (1,256,7,40,41) := by decide
example : result 4 [0x31,0xc0,0x81,0xff,0x80,0,0,0,0x0f,0x92,0xc0,0xc3] (start 0 256 0) =
    some (0,256,7,40,41) := by decide
example : assess .sysv 127 [0x31,0xc0,0x83,0xff,0x80,0x0f,0x92,0xc0,0xc3] =
    .mismatch 128 true false := by decide

-- W06 and W05 differ at opposite sides of the threshold.
example : result 4 [0x83,0xf9,11,0x19,0xc0,0xf7,0xd8,0xc3] (start 0 10 11) =
    some (0,10,7,40,41) := by decide
example : result 4 [0x83,0xff,11,0x19,0xc0,0xf7,0xd8,0xc3] (start 0 10 11) =
    some (1,10,7,40,41) := by decide

-- W16 and W18 alter a second register despite the numerically correct answer.
example : result 5 [0x31,0xd2,0x31,0xc0,0x83,0xf9,10,0x0f,0x96,0xc0,0xc3] (start 0 10 11) =
    some (0,10,0,40,41) := by decide
example : result 5 [0x89,0xff,0x31,0xc0,0x83,0xff,10,0x0f,0x96,0xc0,0xc3]
    (start 0 4294967306 11) = some (1,10,7,40,41) := by decide
example : assess .sysv 10 [0x89,0xff,0x31,0xc0,0x83,0xff,10,0x0f,0x96,0xc0,0xc3] =
    .outside := by decide

-- X07. Wrong convention even though both registers would give one.
example : assess .sysv 0xffffffff [0x31,0xc0,0x83,0xf9,0xff,0x0f,0x96,0xc0,0xc3] =
    .wrongPort .win := by decide
example : assess .win 0xffffffff [0x31,0xc0,0x83,0xf9,0xff,0x0f,0x96,0xc0,0xc3] =
    .accepts := by decide

-- Missing RET, extra suffix, short fuel and unsupported control transfer.
example : result 4 [0x83,0xff,11,0x19,0xc0,0xf7,0xd8] (start 0 10 11) =
    none := by decide
example : result 4 [0x83,0xff,11,0x19,0xc0,0xf7,0xd8,0xc3,0] (start 0 10 11) =
    none := by decide
example : result 3 [0x83,0xff,11,0x19,0xc0,0xf7,0xd8,0xc3] (start 0 10 11) =
    none := by decide
example : result 4 [0x31,0xc0,0x83,0xff,10,0x0f,0x96,0xc0,0xc2,8,0] (start 0 10 11) =
    none := by decide

#print axioms Splendida.Threshold.accepts_iff
#print axioms Splendida.Threshold.port_iff
#print axioms Splendida.Threshold.unsupported_iff
#print axioms Splendida.Threshold.least
#print axioms Splendida.Threshold.schedule
#print axioms Splendida.Threshold.instruction_refinement

end Splendida.Threshold.Tests
