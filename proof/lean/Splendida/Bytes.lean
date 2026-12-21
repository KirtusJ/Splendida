/- SP01, versioned by the first four bytes. Input bytes are data only. -/
namespace Splendida

abbrev Bytes := List UInt8
abbrev Word := BitVec 32
abbrev Wide := BitVec 64

def little (a b c d : UInt8) : Word :=
  d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec

inductive Comparison where
  | short (x : UInt8)
  | wide (a b c d : UInt8)
  deriving Repr

def Comparison.constant : Comparison → Word
  | .short x => x.toBitVec.signExtend 32
  | .wide a b c d => little a b c d

def Comparison.bytes : Comparison → Bytes
  | .short x => [0x83, 0xff, x]
  | .wide a b c d => [0x81, 0xff, a, b, c, d]

inductive Program where
  | below (c : Comparison)
  | inclusive (c : Comparison)
  | borrowNegate (c : Comparison)
  deriving Repr

def Program.bytes : Program → Bytes
  | .below c => [0x31, 0xc0] ++ c.bytes ++ [0x0f, 0x92, 0xc0, 0xc3]
  | .inclusive c => [0x31, 0xc0] ++ c.bytes ++ [0x0f, 0x96, 0xc0, 0xc3]
  | .borrowNegate c => c.bytes ++ [0x19, 0xc0, 0xf7, 0xd8, 0xc3]

private def parse : Bytes → Option Program
  | [0x31,0xc0,0x83,0xff,a,0x0f,0x92,0xc0,0xc3] => some (.below (.short a))
  | [0x31,0xc0,0x83,0xff,a,0x0f,0x96,0xc0,0xc3] => some (.inclusive (.short a))
  | [0x83,0xff,a,0x19,0xc0,0xf7,0xd8,0xc3] => some (.borrowNegate (.short a))
  | [0x31,0xc0,0x81,0xff,a,b,c,d,0x0f,0x92,0xc0,0xc3] => some (.below (.wide a b c d))
  | [0x31,0xc0,0x81,0xff,a,b,c,d,0x0f,0x96,0xc0,0xc3] => some (.inclusive (.wide a b c d))
  | [0x81,0xff,a,b,c,d,0x19,0xc0,0xf7,0xd8,0xc3] => some (.borrowNegate (.wide a b c d))
  | _ => none

/-- A parse suggestion is accepted only against a full re-encoding. -/
def decode (code : Bytes) : Option Program :=
  match parse code with
  | some p => if code = p.bytes then some p else none
  | none => none

theorem roundtrip (p : Program) : parse p.bytes = some p := by
  cases p with
  | below c | inclusive c | borrowNegate c => cases c <;> rfl

theorem exactBytes (code : Bytes) (p : Program) :
    decode code = some p ↔ code = p.bytes := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · split at h
      · cases h
        assumption
      · contradiction
    · contradiction
  · rintro rfl
    simp [decode, roundtrip]

def packet (a b c d : UInt8) (code : Bytes) : Bytes :=
  [0x53,0x50,0x30,0x31,a,b,c,d] ++ code

def unpack : Bytes → Option (Word × Bytes)
  | 0x53::0x50::0x30::0x31::a::b::c::d::code => some (little a b c d, code)
  | _ => none

theorem unpackPacket (a b c d : UInt8) (code : Bytes) :
    unpack (packet a b c d code) = some (little a b c d, code) := by rfl

theorem codeSize (p : Program) :
    p.bytes.length = 8 ∨ p.bytes.length = 9 ∨ p.bytes.length = 11 ∨ p.bytes.length = 12 := by
  cases p with
  | below c | inclusive c | borrowNegate c => cases c <;> simp [Program.bytes, Comparison.bytes]

end Splendida
