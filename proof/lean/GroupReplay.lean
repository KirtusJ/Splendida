import Lean
import Splendida.GroupedProof

/- A kernel declaration about one pair of literal images for *all*
   matching P64 claims. A transfer alone attests no policy or data. -/
open Lean Splendida

private def replay (env : Environment) (a : Traverse.Abi) (k : Nat)
    (base image : Traverse.Bytes) : Bool :=
  let abi := match a with
    | .sysv => mkConst ``Traverse.Abi.sysv
    | .windows => mkConst ``Traverse.Abi.windows
  let args := #[abi,toExpr k,toExpr base,toExpr image]
  let type := mkAppN (mkConst ``Grouped.Transfer) args
  let prem := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst ``Grouped.transfer) args) prem
  let decl := Declaration.thmDecl {
    name := `Splendida.OneTransfer
    levelParams := []
    type, value
  }
  match env.addDeclCore 50000000 decl none true with
  | .ok _ => true
  | .error _ => false

private def receive (input : IO.FS.Stream) : IO ByteArray := do
  let mut b := ByteArray.empty
  for _ in [:229] do
    if b.size > 228 then break
    let buf ← input.read (229-b.size).toUSize
    if buf.isEmpty then break
    b := b ++ buf
  return b

def main (args : List String) : IO UInt32 := do
  let [abi,n] := args | return 3
  let some k := n.toNat? | return 3
  if n.length != 1 || k < 2 || k > 8 then return 3
  let a ← match abi with
    | "sysv" => pure Traverse.Abi.sysv
    | "windows" => pure Traverse.Abi.windows
    | _ => return 3
  try
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    if (← stdin.isTty) || (← stdout.isTty) then return (3 : UInt32)
    let buf ← receive stdin
    if buf.size > 228 then return (2 : UInt32)
    let base := Packed.literal .p64 a
    let img := buf.data.toList
    if !Grouped.frame a k base img then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.GroupedProof}] {} 0
    if !replay env a k base img then return (1 : UInt32)
    let tag : UInt8 := match a with | .sysv => 1 | .windows => 2
    let hdr := ByteArray.mk #[0x47,0x58,0x30,0x31,tag,k.toUInt8,base.length.toUInt8,buf.size.toUInt8]
    stdout.write (hdr ++ ByteArray.mk base.toArray ++ buf)
    stdout.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
