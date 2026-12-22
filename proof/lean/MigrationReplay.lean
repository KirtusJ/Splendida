import Splendida.MigrationSession

open Lean Splendida.MigrationSession

private def snapshot (path : System.FilePath) : IO ByteArray := do
  let f ← IO.FS.Handle.mk path .read
  if ← f.isTty then throw (IO.userError "file required")
  let mut data := ByteArray.empty
  for _ in [:4395] do
    if data.size ≥ 4395 then break
    let part ← f.read (4395-data.size).toUSize
    if part.isEmpty then break
    data := data ++ part
  return data

def main (args : List String) : IO UInt32 := do
  let [left,right] := args | return 3
  try
    let output ← IO.getStdout
    if ← output.isTty then return (3 : UInt32)
    let x ← snapshot left
    let y ← snapshot right
    let some a := parse x | return (2 : UInt32)
    let some b := parse y | return (2 : UInt32)
    if a.l != b.l || a.low != b.low || a.high != b.high then return (1 : UInt32)
    if !(quick a && quick b) then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.Migration},{module := `Splendida.Rows}] {} 0
    if !construct env a b then return (1 : UInt32)
    output.write ("VH01".toUTF8 ++ x ++ y)
    output.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
