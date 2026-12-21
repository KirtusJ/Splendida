import Lean
import Splendida.StateEvidence

/- The positive result needs a kernel theorem over goal, table and witness.
   The input files are data. Search is not imported into this driver. -/
open Lean Splendida

private def checked (env : Environment) (goal : Nat) (table cert : Traverse.Bytes) : Bool :=
  let args := #[toExpr goal, toExpr table, toExpr cert]
  let type := mkAppN (mkConst ``StateEvidence.Claim) args
  let premise := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst ``StateEvidence.sound) args) premise
  let decl := Declaration.thmDecl {
    name := `Splendida.CheckedStateBound
    levelParams := []
    type, value
  }
  match env.addDeclCore 50000000 decl none true with
  | .ok _ => true
  | .error _ => false

private def receive (read : USize → IO ByteArray) (limit : Nat) : IO ByteArray := do
  let mut buf := ByteArray.empty
  for _ in [:limit+1] do
    if buf.size > limit then break
    let part ← read (limit+1-buf.size).toUSize
    if part.isEmpty then break
    buf := buf ++ part
  return buf

private def snapshot (path : System.FilePath) (limit : Nat) : IO ByteArray := do
  let file ← IO.FS.Handle.mk path .read
  if ← file.isTty then throw (IO.userError "file required")
  receive file.read limit

def main (args : List String) : IO UInt32 := do
  let [path, minimum] := args | return 3
  if minimum.length > 2 then return 3
  let some goal := minimum.toNat? | return 3
  if goal < 1 || goal > 16 || toString goal != minimum then return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let t ← snapshot path 1024
    let c ← receive input.read 518
    if t.size > 1024 || t.size < 5 || t[4]! ≥ 16 || c.size > 518 then return (2 : UInt32)
    let table := t.data.toList
    let cert := c.data.toList
    if !StateEvidence.check goal table cert then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.StateEvidence}] {} 0
    if !checked env goal table cert then return (1 : UInt32)
    let hdr := ByteArray.mk #[0x53,0x4e,0x30,0x31,goal.toUInt8,t.size.toUInt8,
      (t.size/256).toUInt8,c.size.toUInt8,(c.size/256).toUInt8]
    output.write (hdr ++ t ++ c)
    output.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
