import Lean
import Splendida.PackedProof

/- The verifier must check the kernel application on precisely the same
   instruction bytes, policy and serialized data before emitting a receipt. -/
open Lean Splendida

private def checked (env : Environment) (fenced : Bool) (l : Packed.Layout) (a : Traverse.Abi)
    (code table data : Traverse.Bytes) : Bool :=
  let mode := match l with
    | .p32 => mkConst ``Packed.Layout.p32
    | .p64 => mkConst ``Packed.Layout.p64
  let abi := match a with
    | .sysv => mkConst ``Traverse.Abi.sysv
    | .windows => mkConst ``Traverse.Abi.windows
  let args := #[toExpr fenced,mode,abi,toExpr code,toExpr table,toExpr data]
  let type := mkAppN (mkConst ``Packed.Receipt) args
  let premise := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst ``Packed.replay) args) premise
  let decl := Declaration.thmDecl {
    name := `Splendida.CheckedPacked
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
  let [layout,abi,tp,cp] := args | return 3
  let (fenced, l) ← match layout with
    | "p32" => pure (false, Packed.Layout.p32)
    | "p64" => pure (false, Packed.Layout.p64)
    | "p32f" => pure (true, Packed.Layout.p32)
    | "p64f" => pure (true, Packed.Layout.p64)
    | _ => return 3
  let a ← match abi with
    | "sysv" => pure Traverse.Abi.sysv
    | "windows" => pure Traverse.Abi.windows
    | _ => return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let t ← snapshot tp 1024
    let limit := Packed.limit fenced
    let c ← snapshot cp limit
    let d ← receive input.read (Packed.bytes l)
    if t.size > 1024 || c.size > limit || d.size != Packed.bytes l then return (2 : UInt32)
    let table := t.data.toList
    let code := c.data.toList
    let data := d.data.toList
    if !Packed.checkFor fenced l a code table data then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.PackedProof}] {} 0
    if !checked env fenced l a code table data then return (1 : UInt32)
    let tag : UInt8 := match a with | .sysv => 1 | .windows => 2
    -- SK01 binds the selected profile by its literal code bytes.
    let hdr := ByteArray.mk #[0x53,0x4b,0x30,0x31,(Packed.width l).toUInt8,tag,
      c.size.toUInt8,t.size.toUInt8,(t.size/256).toUInt8]
    output.write (hdr ++ c ++ t ++ d)
    output.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
