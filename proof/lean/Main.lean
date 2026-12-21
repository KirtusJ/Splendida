import Splendida

open Splendida

/-- Stop at EOF or the first byte beyond the largest valid packet. -/
private def receive (stream : IO.FS.Stream) : IO ByteArray := do
  let mut out := ByteArray.empty
  for _ in [:21] do
    if out.size ≥ 21 then break
    let more ← stream.read (21 - out.size).toUSize
    if more.isEmpty then break
    out := out ++ more
  return out

private def report (x : Word) (actual expected : Bool) : ByteArray :=
  let n := x.toNat
  ⟨#[n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8,
      (n / 16777216).toUInt8, actual.toUInt8, expected.toUInt8]⟩

def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then return 3
  try
    let input ← IO.getStdin
    let out ← IO.getStdout
    if (← input.isTty) || (← out.isTty) then return (3 : UInt32)
    let raw ← receive input
    match review raw.data.toList with
    | .outside => return (2 : UInt32)
    | .accept =>
      out.write raw
      out.flush
      return (0 : UInt32)
    | .mismatch x observed expected =>
      out.write (report x observed expected)
      out.flush
      return (1 : UInt32)
  catch _ => return (3 : UInt32)
