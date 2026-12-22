import Lean
import Splendida.GroupedProof

/- A kernel declaration about one pair of literal images for *all*
   matching P64 claims. A transfer alone attests no policy or data. -/
open Lean Splendida

private def replay (env : Environment) (fenced : Bool) (a : Traverse.Abi) (k : Nat)
    (base image : Traverse.Bytes) : Bool :=
  let abi := match a with
    | .sysv => mkConst ``Traverse.Abi.sysv
    | .windows => mkConst ``Traverse.Abi.windows
  let args := #[toExpr fenced,abi,toExpr k,toExpr base,toExpr image]
  let type := mkAppN (mkConst ``Grouped.TransferFor) args
  let prem := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst ``Grouped.transferFor) args) prem
  let decl := Declaration.thmDecl {
    name := `Splendida.OneTransfer
    levelParams := []
    type, value
  }
  match env.addDeclCore 50000000 decl none true with
  | .ok _ => true
  | .error _ => false

private def receive (input : IO.FS.Stream) (limit : Nat) : IO ByteArray := do
  let mut b := ByteArray.empty
  for _ in [:limit+1] do
    if b.size > limit then break
    let buf ← input.read (limit+1-b.size).toUSize
    if buf.isEmpty then break
    b := b ++ buf
  return b

def main (args : List String) : IO UInt32 := do
  let (fenced, abi, n) ← match args with
    | [abi,n] => pure (false, abi, n)
    | ["--fenced",abi,n] => pure (true, abi, n)
    | _ => return 3
  if n.length != 1 then return 3
  let some k := n.toNat? | return 3
  if k < 2 || k > 8 then return 3
  let a ← match abi with
    | "sysv" => pure Traverse.Abi.sysv
    | "windows" => pure Traverse.Abi.windows
    | _ => return 3
  try
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    if (← stdin.isTty) || (← stdout.isTty) then return (3 : UInt32)
    let limit := Grouped.limit fenced
    let buf ← receive stdin limit
    if buf.size > limit then return (2 : UInt32)
    let base := Packed.literalFor fenced .p64 a
    let img := buf.data.toList
    if !Grouped.frameFor fenced a k base img then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.GroupedProof}] {} 0
    if !replay env fenced a k base img then return (1 : UInt32)
    let tag : UInt8 := match a with | .sysv => 1 | .windows => 2
    -- GX01 includes both images. Compare the entire pair in the requested mode.
    let hdr := ByteArray.mk #[0x47,0x58,0x30,0x31,tag,k.toUInt8,base.length.toUInt8,buf.size.toUInt8]
    stdout.write (hdr ++ ByteArray.mk base.toArray ++ buf)
    stdout.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
