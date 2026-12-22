import Splendida.Grouped
import Splendida.PackedProof

/- GB01 and GB01F. This model takes the instruction effects, readable mappings and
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

def codeFor (fenced : Bool) (a : Abi) (k : Nat) : Bytes :=
  let barrier := LoadPlan.barrier fenced
  let body := barrier ++ mainBlock k
  let size := body.length + 4
  let tail := barrier ++ oneByte 0 ++ [0x49,0xff,0xc1,0xff,0xca,0x75]
  let short := tail.length + 1
  enter a ++ [0x31,0xc0,0xc1,0xe1,3,0x83,0xfa,UInt8.ofNat k,0x0f,0x82] ++
    little 4 size ++ body ++ little 4 (W32-size) ++
    [0x85,0xd2,0x74,UInt8.ofNat short] ++ tail ++
    [UInt8.ofNat (256-short),0xc1,0xe9,3,0x83,0xe1,7,
     0x48,0xc1,0xe1,32,0x48,0x09,0xc8,0xc3]

def code := codeFor false

def limit (fenced : Bool) : Nat := if fenced then 234 else 228

/-- The k unsigned byte loads share one guard. The residual loop has a
    separate length test, target and single-byte decrement. -/
def plan (fenced : Bool) (a : Abi) (k : Nat) : LoadPlan.Plan :=
  let head := (enter a).length + 14
  let residue := head + 18*k + 16 + (LoadPlan.barrier fenced).length
  ⟨k, head, residue + 4⟩

def placed (fenced : Bool) (a : Abi) (k : Nat) (image : Bytes) : Bool :=
  let s := plan fenced a k
  let residue := s.tail - 4
  let finish := image.length - 14
  let start := LoadPlan.barrier fenced ++ oneByte 0
  let heads := LoadPlan.bytesAt image s.head start && LoadPlan.bytesAt image s.tail start
  let edges :=
    LoadPlan.jumps image (s.head - 6) [0x0f,0x82] 4 residue &&
    LoadPlan.jumps image (residue - 6) [0x0f,0x83] 4 s.head &&
    LoadPlan.bytesAt image residue [0x85,0xd2] &&
    LoadPlan.jumps image (s.tail - 2) [0x74] 1 finish &&
    LoadPlan.jumps image (finish - 2) [0x75] 1 s.tail &&
    LoadPlan.bytesAt image finish [0xc1,0xe9,3,0x83,0xe1,7]
  decide (image.length ≤ limit fenced) && (heads && edges)

set_option maxRecDepth 4096 in
/-- Evaluate relative branch destinations in each of the 28 legal images.
    This checks both back edges against the head PCs used by the model. -/
theorem framingFor (fenced : Bool) (k : Nat) (lower : 2 ≤ k) (upper : k ≤ 8) (a : Abi) :
    placed fenced a k (codeFor fenced a k) = true := by
  have all : ∀ i : Fin 7,
      placed fenced a (i.val+2) (codeFor fenced a (i.val+2)) = true := by
    cases fenced <;> cases a <;> decide +kernel
  simpa only [Nat.sub_add_cancel lower] using all ⟨k-2, by omega⟩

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
    simp only [code,codeFor,LoadPlan.barrier,Bool.false_eq_true,if_false,List.nil_append,
      List.length_append,little_length]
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

def frameFor (fenced : Bool) (a : Abi) (k : Nat) (base image : Bytes) : Bool :=
  base == Packed.literalFor fenced .p64 a && decide (2 ≤ k ∧ k ≤ 8) &&
    image == codeFor fenced a k

def checkFor (fenced : Bool) (a : Abi) (k : Nat) (image table data : Bytes) : Bool :=
  let base := Packed.literalFor fenced .p64 a
  frameFor fenced a k base image && Packed.checkFor fenced .p64 a base table data

def frame := frameFor false
def check := checkFor false

def Schedule (fenced : Bool) (a : Abi) (k : Nat) (image : Bytes) : Prop :=
  placed fenced a k image = true ∧
  ∀ m p, LoadPlan.Executes (plan fenced a k) (shift m p) m

/-- The scalar trace and return guarantees hold for the grouped loop
    because the complete modeled positions, including traces, coincide. -/
def ClaimFor (fenced : Bool) (a : Abi) (k : Nat) (image table data : Bytes) : Prop :=
  2 ≤ k ∧ k ≤ 8 ∧ image = codeFor fenced a k ∧ image.length ≤ limit fenced ∧
  Schedule fenced a k image ∧
  ∃ t, readTable table = some t ∧ t.last.toNat < 8 ∧
   data = encoded .p64 t ∧ data.length = 2048 ∧ Executes .p64 t data ∧
   ∀ (mem : Nat → UInt8) (ptr len p : Nat) (s : State t),
      run (shift mem p) mem k ptr len (init .p64 s.val) =
      Countdown.run (Packed.step .p64 mem p) mem ptr len (init .p64 s.val)

/-- Both images and their head PCs are certified independently of the
    implication. Only a P64 claim for this ABI and schedule can supply data. -/
def TransferFor (fenced : Bool) (a : Abi) (k : Nat) (base image : Bytes) : Prop :=
  base = Packed.literalFor fenced .p64 a ∧ 2 ≤ k ∧ k ≤ 8 ∧ image = codeFor fenced a k ∧
  Packed.placed fenced a base = true ∧ Schedule fenced a k image ∧
  ∀ table data, Packed.ClaimFor fenced .p64 a base table data →
                  ClaimFor fenced a k image table data

def Claim := ClaimFor false
def Transfer := TransferFor false

theorem transferFor (fenced : Bool) (a : Abi) (k : Nat) (base image : Bytes)
    (valid : frameFor fenced a k base image = true) : TransferFor fenced a k base image := by
  simp only [frameFor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨baseOk,lower,upper⟩,eq⟩ := valid
  subst image base
  have atHeads := framingFor fenced k lower upper a
  have schedule : Schedule fenced a k (codeFor fenced a k) :=
    ⟨atHeads, fun _ _ => LoadPlan.exact_run _ _ _ (show 0 < k by omega)⟩
  refine ⟨rfl,lower,upper,rfl,Packed.framing _ _ _,schedule,?_⟩
  intro table data old
  obtain ⟨t,read,small,_,payload,size,ex⟩ := old
  have top : (codeFor fenced a k).length ≤ limit fenced := by
    rw [placed, Bool.and_eq_true] at atHeads
    exact of_decide_eq_true atHeads.1
  refine ⟨lower,upper,rfl,top,schedule,t,read,small,payload,size,ex,?_⟩
  intro m ptr len p s
  rw [normalized,equivalent _ _ _ _ _ _ (by omega)]

theorem apply_transferFor {fenced : Bool} {a : Abi} {k : Nat} {base image table data : Bytes}
    (cert : TransferFor fenced a k base image)
    (old : Packed.ClaimFor fenced .p64 a base table data) : ClaimFor fenced a k image table data := by
  obtain ⟨_, _, _, _, _, _, carry⟩ := cert
  exact carry table data old

theorem soundFor (fenced : Bool) (a : Abi) (k : Nat) (image table data : Bytes)
    (ok : checkFor fenced a k image table data = true) : ClaimFor fenced a k image table data := by
  rw [checkFor, Bool.and_eq_true] at ok
  exact apply_transferFor (transferFor _ _ _ _ _ ok.1) (Packed.replay _ _ _ _ _ _ ok.2).1

theorem transfer (a : Abi) (k : Nat) (base image : Bytes)
    (valid : frame a k base image = true) : Transfer a k base image :=
  transferFor false a k base image valid

theorem apply_transfer {a : Abi} {k : Nat} {base image table data : Bytes}
    (cert : Transfer a k base image)
    (old : Packed.Claim .p64 a base table data) : Claim a k image table data :=
  apply_transferFor cert old

theorem sound (a : Abi) (k : Nat) (image table data : Bytes)
    (ok : check a k image table data = true) : Claim a k image table data :=
  soundFor false a k image table data ok

/-- Every logged PC of a GB01F schedule starts with LFENCE followed by
    the zero-offset input load. Only the first load of each group is fenced. -/
theorem guarded_run {a : Abi} {k : Nat} {base image : Bytes}
    (receipt : TransferFor true a k base image) {m : Nat → UInt8} {ptr len p : Nat}
    {st : Reg} {d : Countdown.Position Reg}
    (ran : Countdown.run (Packed.step .p64 m p) m ptr len st = some d) :
    let s := plan true a k
    LoadPlan.run s (shift m p) m ptr len st = some (d, LoadPlan.visits s (len % W32)) ∧
    ∀ pc ∈ LoadPlan.visits s (len % W32),
      LoadPlan.bytesAt image pc ([0x0f,0xae,0xe8] ++ oneByte 0) = true := by
  obtain ⟨_, _, _, _, _, ⟨frame, model⟩, _⟩ := receipt
  simp only [placed, Bool.and_eq_true] at frame
  obtain ⟨_, ⟨head, tail⟩, _⟩ := frame
  rw [← normalized] at ran
  intro s
  refine ⟨LoadPlan.same_run (model m p) ran, ?_⟩
  intro pc visit
  exact LoadPlan.at_visit visit head tail

#print axioms guarded_run
#print axioms framingFor
#print axioms transferFor
#print axioms soundFor
#print axioms transfer
#print axioms framing
#print axioms sound
end Splendida.Grouped
