import Splendida.PackedStep

/-! Literals and the claim for the four fixed leaf bodies. The mapping
    from x86 encodings to these instruction effects remains a premise. -/
namespace Splendida.Packed
open Representation Cursor Traverse

def enter : Abi → Bytes
  | .sysv => [0x49,0x89,0xcb,0x49,0x89,0xf9,0x0f,0xb6,0xca,0x89,0xf2]
  | .windows => [0x4d,0x89,0xcb,0x49,0x89,0xc9,0x41,0x0f,0xb6,0xc8]

def loopTail : Layout → Bytes
  | .p32 => [0x29,0xc1,0xe1,2,0x45,0x0f,0xb6,1,0x47,0x8b,4,0x83,0x41,0xd3,0xe8,
      0x44,0x89,0xc1,0xc1,0xe1,2,0x41,0x0f,0xba,0xe0,3,0x83,0xd0,0,0x49,0xff,0xc1,
      0xff,0xca,0x75,0xe0,0x44,0x89,0xc1]
  | .p64 => [0x26,0xc1,0xe1,3,0x45,0x0f,0xb6,1,0x4f,0x8b,4,0xc3,0x49,0xd3,0xe8,
      0x44,0x89,0xc1,0x41,0x0f,0xba,0xe0,6,0x83,0xd0,0,0x49,0xff,0xc1,0xff,0xca,
      0x75,0xe3,0xc1,0xe9,3]

def literal (l : Layout) (a : Abi) : Bytes :=
  enter a ++ [0x31,0xc0,0x85,0xd2,0x74] ++ loopTail l ++
    [0x83,0xe1,7,0x48,0xc1,0xe1,32,0x48,0x09,0xc8,0xc3]

def check (l : Layout) (a : Abi) (image table data : Bytes) : Bool :=
  match readTable table with
  | none => false
  | some t => decide (t.last.toNat < 8) && image == literal l a && data == encoded l t

def result (l : Layout) (r : Reg) (n : Nat) :=
  (finish l r * W32 + n) % W64

/-- An input read is followed by the table read addressed by that input.
    The model records architectural data reads only. -/
def reads (l : Layout) (mem : Nat → UInt8) (p : Nat) (trace : List Nat) :=
  trace.map (fun i => (i, addr l p (mem i), width l))

def Executes (l : Layout) (t : Spec) (data : Bytes) : Prop :=
  ∀ (mem : Nat → UInt8) (ptr len p : Nat) (s : State t),
  let n := len % W32
  let out := Fold.run t.rule s (slice mem ptr 0 n)
  ptr + n ≤ W64 → p + bytes l ≤ W64 → slice mem p 0 (bytes l) = data →
  ∃ d, Countdown.run (step l mem p) mem ptr len (init l s.val) = some d ∧
    d.ptr = (ptr+n)%W64 ∧ d.left = 0 ∧ d.count ≤ n ∧
    d.trace = (List.range n).map (fun j => ptr+j) ∧
    reads l mem p d.trace = (List.range n).map
      (fun j => (ptr+j,p + offset l (mem (ptr+j)),width l)) ∧
    (∀ x, p ≤ addr l p x ∧ addr l p x + width l ≤ p + data.length) ∧
    finish l d.st = out.1.val ∧ d.count = out.2 ∧
    result l d.st d.count % W32 = out.2 ∧
    result l d.st d.count / W32 = out.1.val ∧
    result l d.st d.count < 34359738368

theorem complete (l : Layout) (t : Spec) (small : t.last.toNat < 8) :
    Executes l t (encoded l t) := by
  intro m ptr len p s n out fit addrFit contents
  obtain ⟨d,ran,final,left,bd,tr,ag⟩ :=
    Countdown.run_value (step l m p) m ptr len (init l s.val) fit
  have eq := through l t small m p addrFit contents s _ (start l s.val
    (by have := s.isLt; omega)) (slice m ptr 0 n)
  rw [← ag] at eq
  have sc : finish l d.st = out.1.val := eq.1.2
  have ct : d.count = out.2 := eq.2
  refine ⟨d,ran,final,left,bd,tr,?_,?_,sc,ct,?_⟩
  · simp only [reads,tr,n,List.map_map,Function.comp_def,(footprint l p addrFit _).1]
  · intro x
    rw [encoded, rows_size]
    exact (footprint l p addrFit x).2
  · have hn : d.count < W32 := Nat.lt_of_le_of_lt bd (Nat.mod_lt len (by decide))
    have hs : out.1.val < 8 := by have := out.1.isLt; omega
    unfold result W32 W64
    unfold W32 at hn
    omega

def Claim (l : Layout) (a : Abi) (image table data : Bytes) : Prop :=
  ∃ t, readTable table = some t ∧ t.last.toNat < 8 ∧
    image = literal l a ∧ data = encoded l t ∧
    data.length = bytes l ∧ Executes l t data

theorem sound (l : Layout) (a : Abi) (image table data : Bytes)
    (ok : check l a image table data = true) : Claim l a image table data := by
  unfold check at ok
  split at ok
  next => contradiction
  next t h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨small,im⟩,raw⟩ := ok
    subst data
    exact ⟨t,h,small,im,rfl,rows_size l t 0 256,complete l t small⟩

#print axioms sound
end Splendida.Packed
