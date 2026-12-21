import Splendida.Register

/-! A literal EF01 reader. The caller selects an ABI. Exactly one traversal
    frame, a bounded sequence of typed rules and both signed displacements
    must agree. The handful of instruction meanings are model assumptions. -/
namespace Splendida.Traverse
open Register

inductive Abi where | sysv | windows
  deriving DecidableEq, Repr
abbrev Bytes := List UInt8

def entry : Abi → Bytes
  | .windows => [0x45,0x0f,0xb6,0xd0]
  | .sysv => [0x48,0x89,0xf9,0x44,0x0f,0xb6,0xd2,0x89,0xf2]

def frame (a : Abi) (body : Bytes) : Bytes :=
  let delta := 13 + body.length
  entry a ++ [0x31,0xc0,0x45,0x31,0xc9,0x41,0x39,0xd1,0x73, UInt8.ofNat delta,
              0x46,0x0f,0xb6,0x04,0x09] ++ body ++
    [0x41,0xff,0xc1,0x41,0x39,0xd1,0x72, UInt8.ofNat (256-delta),
     0x49,0xc1,0xe2,0x20,0x4c,0x09,0xd0,0xc3]

def reg : Nat → Option Reg
  | 0 => some .input
  | 2 => some .state
  | 3 => some .temp
  | _ => none

def cc : UInt8 → Option Condition
  | 0x92 => some .below
  | 0x93 => some .ge
  | 0x94 => some .eq
  | 0x95 => some .ne
  | 0x96 => some .le
  | 0x97 => some .above
  | _ => none

def compareAndSet (x : Reg) (y : Arg) : Bytes → Option (Instruction × Bytes)
  | 0x41 :: 0x0f :: c :: m :: tail => do
      guard (0xc0 ≤ m ∧ m ≤ 0xc7)
      let z ← reg (m.toNat - 0xc0)
      let relation ← cc c
      return (.put z (.test relation x y), tail)
  | _ => none

def logic : Nat → Option Operator
  | 4 => some .conj
  | 1 => some .disj
  | 6 => some .xor
  | _ => none

def first : Bytes → Option (Instruction × Bytes)
  | rex :: op :: m :: tail => do
    guard (m.toNat ≥ 192)
    let x ← reg (m.toNat % 8)
    let digit := (m.toNat / 8) % 8
    match rex, op, tail with
    | 0x45, 0x89, _ => return (.put x (.copy (← reg digit)), tail)
    | 0x45, 0x39, _ => compareAndSet x (.reg (← reg digit)) tail
    | 0x45, _, _ =>
      guard (op.toNat % 8 = 1)
      return (.put x (.logic (← logic (op.toNat / 8)) x (.reg (← reg digit))), tail)
    | 0x41, 0x80, k :: more =>
      if digit = 7 then compareAndSet x (.lit k) more
      else return (.put x (.logic (← logic digit) x (.lit k)), more)
    | 0x41, 0xf6, _ =>
      guard (digit = 3)
      return (.put x (.neg x), tail)
    | 0x44, 0x01, _ =>
      guard (x = .input)
      return (.emit (← reg digit), tail)
    | _, _, _ => none
  | _ => none

def read : Nat → Bytes → Option (List Instruction)
  | _, [] => some []
  | 0, _ :: _ => none
  | n+1, b :: tail => do
    let (i, more) ← first (b :: tail)
    return i :: (← read n more)

def parse (a : Abi) (image : Bytes) : Option (List Instruction) := do
  let size := image.length - ((entry a).length + 31)
  guard (6 ≤ size ∧ size ≤ 114)
  let body := (image.drop ((entry a).length + 15)).take size
  guard (image = frame a body)
  read 38 body

def decode (a : Abi) (image : Bytes) : Option (List Instruction) :=
  match parse a image with
  | none => none
  | some p => if typed p then some p else none

theorem decode_typed {a : Abi} {image : Bytes} {p : List Instruction}
    (ok : decode a image = some p) : typed p = true := by
  unfold decode at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok; assumption
    · contradiction

theorem accept {a : Abi} {image : Bytes} {p : List Instruction}
    (ok : decode a image = some p) (s x j : UInt8) :
    let v := eval (enter s x j) p
    v.adds = 1 ∧ v.count ≤ 1 ∧
    (v.lanes .state, v.count) = ((step p s x).1, Fold.weight (step p s x).2) :=
  ⟨(sound (decode_typed ok) s x j 0).1, (sound (decode_typed ok) s x j 0).2.1,
   exact_event (decode_typed ok) s x j⟩

#print axioms accept
end Splendida.Traverse
