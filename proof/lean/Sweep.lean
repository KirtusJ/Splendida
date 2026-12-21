import Splendida
open Splendida

-- A fixed-size temporary test row, never an input to the public assistant.
def agrees (row : ByteArray) : Bool := Id.run do
  if row.size != 29 || row[0]!.toNat > 21 then return false
  let n := row[0]!.toNat
  let actual := review (row.extract 1 (1 + n)).data.toList
  let payload := row.extract 23 29
  let empty := payload.data.all (· == 0)
  match actual with
  | .accept => return row[22]! == 0 && empty
  | .outside => return row[22]! == 2 && empty
  | .mismatch x got want =>
    return row[22]! == 1 &&
      x == little row[23]! row[24]! row[25]! row[26]! &&
      got.toUInt8 == row[27]! && want.toUInt8 == row[28]!

def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let input ← IO.FS.readBinFile file
  if input.size == 0 || input.size % 29 != 0 then return 2
  for i in [:input.size / 29] do
    unless agrees (input.extract (i*29) (i*29+29)) do
      IO.eprintln s!"disagreement at row {i}"
      return 1
  IO.println s!"{input.size / 29} rows match"
  return 0
