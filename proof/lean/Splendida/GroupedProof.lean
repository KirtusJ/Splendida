import Splendida.Grouped
import Splendida.PackedProof

/- GB01. This model takes the instruction effects, readable mappings and
   BMI2 support as premises. It derives block and suffix safety from the
   scalar countdown. It is not a general x86 decoder. -/
namespace Splendida.Grouped
open Representation Traverse Packed Cursor

def oneByte (j : Nat) : Bytes :=
  [0x45,0x0f,0xb6,0x41,UInt8.ofNat j,0xc4,0x82,0xf3,0xf7,0x0c,0xc3,
   0x0f,0xba,0xe1,6,0x83,0xd0,0]

def mainBlock (k : Nat) : Bytes :=
  (List.range k).flatMap oneByte ++
    [0x49,0x83,0xc1,UInt8.ofNat k,0x83,0xea,UInt8.ofNat k,
     0x83,0xfa,UInt8.ofNat k,0x0f,0x83]

def code (a : Abi) (k : Nat) : Bytes :=
  let body := mainBlock k
  let size := body.length + 4
  enter a ++ [0x31,0xc0,0xc1,0xe1,3,0x83,0xfa,UInt8.ofNat k,0x0f,0x82] ++
    little 4 size ++ body ++ little 4 (W32-size) ++
    [0x85,0xd2,0x74,25] ++ oneByte 0 ++
    [0x49,0xff,0xc1,0xff,0xca,0x75,0xe7,0xc1,0xe9,3,0x83,0xe1,7,
     0x48,0xc1,0xe1,32,0x48,0x09,0xc8,0xc3]

set_option maxRecDepth 4096 in
theorem framing (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 8) (a : Abi) :
    let n := (mainBlock k).length + 4
    n = 18*k+16 ∧ n < 2^31 ∧ load (little 4 n) = n ∧
    load (little 4 (W32-n)) + n = W32 ∧
    (oneByte 0).length+7 = 25 ∧ 0xe7 + 25 = 256 ∧
    (code a k).length = (enter a).length + n + 57 ∧ (code a k).length ≤ 228 := by
  intro n
  have all : ∀ j : Fin 9, (mainBlock j.val).length + 4 = 18*j.val + 16 := by decide
  have eq : n = 18*k+16 := all ⟨k,by omega⟩
  have h : n < 2^31 := by omega
  have size : (code a k).length = (enter a).length+n+57 := by
    simp only [code,List.length_append,little_length]
    have len : (oneByte 0).length = 18 := rfl
    simp only [List.length_cons,List.length_nil,len]
    unfold n
    omega
  have entry : (enter a).length ≤ 11 := by cases a <;> decide
  refine ⟨eq,h,load_little (by omega),?_,rfl,rfl,size,by omega⟩
  rw [load_little (by unfold W32; omega)]
  unfold W32
  omega

/-- Only low ECX is live between transitions. The second field is
    a ghost copy, not an assertion about the physical R8D register. -/
def shift (m : Nat → UInt8) (p : Nat) : Fold.Step Reg :=
  fun r x =>
   let v := read .p64 m p x / 2^(r.ecx % 64)
   let w := v % W32
   (⟨w,w⟩,decide (w/64%2 = 1))

theorem normalized (m : Nat → UInt8) (p : Nat) :
    shift m p = Packed.step .p64 m p := by
  funext r x
  have eq : key .p64 r = r.ecx % 64 := by
    simp only [key,width]
    omega
  simp only [shift,Packed.step,eq,Packed.advance]

def check (a : Abi) (k : Nat) (image table data : Bytes) : Bool :=
  decide (2 ≤ k ∧ k ≤ 8) && image == code a k &&
    Packed.check .p64 a (Packed.literal .p64 a) table data

/-- The scalar trace and return guarantees hold for the grouped loop
    because the complete modeled positions, including traces, coincide. -/
def Claim (a : Abi) (k : Nat) (image table data : Bytes) : Prop :=
  2 ≤ k ∧ k ≤ 8 ∧ image = code a k ∧ image.length ≤ 228 ∧
  ∃ t, readTable table = some t ∧ t.last.toNat < 8 ∧
   data = encoded .p64 t ∧ data.length = 2048 ∧ Executes .p64 t data ∧
   ∀ (mem : Nat → UInt8) (ptr len p : Nat) (s : State t),
      run (shift mem p) mem k ptr len (init .p64 s.val) =
      Countdown.run (Packed.step .p64 mem p) mem ptr len (init .p64 s.val)

/-- A policy-independent certificate. Include the frame facts explicitly:
    a vacuous implication from an impossible scalar premise will not do. -/
def Transfer (a : Abi) (k : Nat) (base image : Bytes) : Prop :=
  base = Packed.literal .p64 a ∧ 2 ≤ k ∧ k ≤ 8 ∧ image = code a k ∧
  ∀ table data, Packed.Claim .p64 a base table data →
                  Claim a k image table data

def frame (a : Abi) (k : Nat) (base image : Bytes) : Bool :=
  base == Packed.literal .p64 a && decide (2 ≤ k ∧ k ≤ 8) && image == code a k

theorem transfer (a : Abi) (k : Nat) (base image : Bytes)
    (valid : frame a k base image = true) : Transfer a k base image := by
  simp only [frame,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨baseOk,lower,upper⟩,eq⟩ := valid
  refine ⟨baseOk,lower,upper,eq,?_⟩
  intro table data old
  obtain ⟨t,read,small,_,payload,size,ex⟩ := old
  have top := (framing k lower upper a).2.2.2.2.2.2.2
  refine ⟨lower,upper,eq,eq.symm ▸ top,t,read,small,payload,size,ex,?_⟩
  intro m ptr len p s
  rw [normalized,equivalent _ _ _ _ _ _ (by omega)]

theorem apply_transfer {a : Abi} {k : Nat} {base image table data : Bytes}
    (cert : Transfer a k base image)
    (old : Packed.Claim .p64 a base table data) : Claim a k image table data :=
  cert.2.2.2.2 _ _ old

theorem sound (a : Abi) (k : Nat) (image table data : Bytes)
    (ok : check a k image table data = true) : Claim a k image table data := by
  simp only [check,Bool.and_eq_true] at ok
  exact apply_transfer (transfer a k (Packed.literal .p64 a) image (by
    simpa only [frame, beq_self_eq_true,true_and,Bool.and_eq_true] using ok.1))
    (Packed.sound _ _ _ _ _ ok.2)

#print axioms transfer
#print axioms framing
#print axioms sound
end Splendida.Grouped
