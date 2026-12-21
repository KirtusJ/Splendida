import Splendida.RegisterRule
import Splendida.Representation

/-! ER01 literal decoder. Reuse EF01 for each ordinary rule. Check full
    encodings, including both displacements, before assigning meanings. -/
namespace Splendida.RegisterImage
open Traverse RegisterRule

def prefixBytes : Abi → Bytes
  | .windows => [0x49,0x89,0xc9,0x45,0x0f,0xb6,0xd0]
  | .sysv => [0x49,0x89,0xf9,0x44,0x0f,0xb6,0xd2,0x89,0xf2]

def word (n : Nat) : Bytes :=
  [UInt8.ofNat n, UInt8.ofNat (n/256), UInt8.ofNat (n/65536), UInt8.ofNat (n/16777216)]

def envelope (a : Abi) (body : Bytes) : Bytes :=
  let distance := body.length + 15
  prefixBytes a ++ [0x31,0xc0,0x85,0xd2,0x0f,0x84] ++ word distance ++
    [0x45,0x0f,0xb6,1] ++ body ++ [0x49,0xff,0xc1,0xff,0xca,0x0f,0x85] ++
    word (4294967296 - distance) ++ [0x49,0xc1,0xe2,0x20,0x4c,0x09,0xd0,0xc3]

def little : Bytes → Nat
  | [] => 0
  | b :: more => b.toNat + 256 * little more

def takeExact (patternBytes input : Bytes) : Option Bytes := do
  guard (input.take patternBytes.length = patternBytes)
  return input.drop patternBytes.length

def choose (tiers : List (UInt8 × Nat)) (x : UInt8) : Nat :=
  tiers.foldl (fun acc pair => if pair.1 ≤ x then pair.2 else acc) 0

def nibble (n index : Nat) := UInt8.ofNat ((n >>> (4*index)) % 16)

def moreBanks : Nat → Nat → Bytes → Option (List (UInt8 × Nat) × Bytes)
  | 0, _, input => some ([],input)
  | k+1, lo, 0x41::0x80::0xf8::cut::0x48::0xb9::input => do
    guard (lo ≤ cut.toNat)
    let rest ← takeExact [0x4c,0x0f,0x43,0xd9] (input.drop 8)
    let (rows, finalBytes) ← moreBanks k (cut.toNat+1) rest
    return ((cut,little (input.take 8)) :: rows, finalBytes)
  | _+1, _, input => some ([],input)

def bank (input : Bytes) : Option (Rule × Bytes) := do
  let tail ← takeExact [0x41,0xbb,0,0,0,0] input
  let (rows, rest) ← moreBanks 8 0 tail
  guard (!rows.isEmpty)
  let endBytes ← takeExact [0x44,0x89,0xc1,0xc1,0xe1,2,0x49,0xd3,0xeb,0x41,0x83,0xe3,15] rest
  return (.extra (.byte .temp (fun x _ => nibble (choose rows x) (x.toNat%16))),endBytes)

def select (lo width scale bits : Nat) (invert : Bool) (x y : UInt8) : Bool :=
  let group := (x.toNat - lo) / scale
  let bit := 8*group + y.toNat%8
  let hit := decide (lo ≤ x.toNat ∧ x.toNat < lo+width) && bits.testBit bit
  hit != invert

def window (input : Bytes) : Option (Rule × Bytes) := do
  let base::0::0::0::xs ← takeExact [0x44,0x89,0xc1,0x81,0xe9] input | none
  let lo::hi::0::0::ys ← takeExact [0x81,0xf9] xs | none
  let data ← takeExact [0x45,0x19,0xc0,0x41,0x81,0xe0] ys
  let shift::tail ← takeExact [0xc1,0xe9] (data.drop 4) | none
  guard (shift.toNat ≤ 6)
  let size := little [lo,hi]
  let scale := 2 ^ shift.toNat
  guard (size = 4 * scale ∧ base.toNat + size ≤ 256)
  let cc::rest ← takeExact [0xc1,0xe1,3,0x41,0xd3,0xe8,0x44,0x89,0xd1,
    0x83,0xe1,7,0x41,0x0f,0xa3,0xc8,0x41,0x0f] tail | none
  guard (cc = 0x92 ∨ cc = 0x93)
  let after ← takeExact [0xc0,0x45,0x0f,0xb6,0xc0] rest
  return (.extra (.bit .input
    (select base.toNat size scale (little (data.take 4)) (cc == 0x93))),after)

def replaceState (input : Bytes) : Option (Rule × Bytes) := do
  let tail ← takeExact [0x44,0x89,0xd1,0xc1,0xe1,2,0x41,0xba] input
  let rest ← takeExact [0x41,0xd3,0xea,0x41,0x83,0xe2,15] (tail.drop 4)
  let bits := little (tail.take 4)
  return (.extra (.byte .state (fun _ y => nibble bits (y.toNat%8))),rest)

def readOne (code : Bytes) : Option (Rule × Bytes) :=
  match code with
  | 0x41::0xbb::_ => bank code
  | 0x44::0x89::0xc1::_ => window code
  | 0x44::0x89::0xd1::_ => replaceState code
  | _ => (Traverse.first code).map (fun p => (.base p.1, p.2))

def read : Nat → Bytes → Option (List Rule)
  | _, [] => some []
  | 0, _::_ => none
  | n+1, b::bs => do
    let (r,tail) ← readOne (b::bs)
    return r :: (← read n tail)

def parse (a : Abi) (image : Bytes) : Option (List Rule) := do
  let n := image.length - ((prefixBytes a).length + 33)
  guard (6 ≤ n ∧ n ≤ 192)
  let code := (image.drop ((prefixBytes a).length+14)).take n
  guard (image = envelope a code)
  read 64 code

def decode (a : Abi) (image : Bytes) : Option (List Rule) :=
  match parse a image with
  | none => none
  | some p => if RegisterRule.typed p then some p else none

theorem typed {a : Abi} {image : Bytes} {p : List Rule}
    (h : decode a image = some p) : RegisterRule.typed p = true := by
  unfold decode at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

end Splendida.RegisterImage
