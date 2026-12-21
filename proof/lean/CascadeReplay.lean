import Lean
import Splendida.RowSession

/- The kernel sees one common target list, both in the cascade claim and in
   the image claim. The upper limit is an operational bound for this driver. -/
open Lean Splendida

private def kernel (env : Environment) (abi : Option Traverse.Abi)
    (a b d t w i m : Traverse.Bytes) : Bool :=
  let base := #[toExpr a, toExpr b, toExpr d, toExpr t, toExpr w]
  let (claim, sound, args) := match abi with
    | none => (``Cascade.Claim, ``Cascade.sound, base)
    | some mode =>
      let arg := match mode with
        | .sysv => mkConst ``Traverse.Abi.sysv
        | .windows => mkConst ``Traverse.Abi.windows
      (``CascadeBridge.Claim, ``CascadeBridge.sound, #[arg] ++ base ++ #[toExpr i, toExpr m])
  let type := mkAppN (mkConst claim) args
  let premise := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst sound) args) premise
  let decl := Declaration.thmDecl {
    name := `Splendida.CascadeSession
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

private def envelope (t : ByteArray) : Bool :=
  5 ≤ t.size && t.size ≤ 1024 && t[4]! < 16

def main (args : List String) : IO UInt32 := do
  let (direct, paths) := match args with
    | "--direct" :: xs => (true,xs)
    | xs => (false,xs)
  let a :: b :: d :: target :: rest := paths | return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let (abi, img, rep) ← match rest with
      | [] => pure (none, ByteArray.empty, ByteArray.empty)
      | [name,image,cert] => do
        let x ← match name with
          | "sysv" => pure Traverse.Abi.sysv
          | "windows" => pure Traverse.Abi.windows
          | _ => return (3 : UInt32)
        pure (some x, ← snapshot image 234, ← snapshot cert 22)
      | _ => return (3 : UInt32)
    let l ← snapshot a 1024
    let z ← snapshot b 1024
    let r ← snapshot d 1024
    let q ← snapshot target 1024
    let p ← receive input.read 23
    if !([l,z,r,q].all envelope) || p.size > 23 || img.size > 234 || rep.size > 22 then
      return (2 : UInt32)
    if (l[4]!.toNat + 1) * (z[4]!.toNat + 1) > 16 then return (2 : UInt32)
    let A := l.data.toList
    let B := z.data.toList
    let D := r.data.toList
    let T := q.data.toList
    let S := p.data.toList
    let I := img.data.toList
    let M := rep.data.toList
    if !Cascade.check A B D T S then return (1 : UInt32)
    if let some mode := abi then
      if !RegisterProof.check mode I T M then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.Rows}] {} 0
    if direct then
      if !kernel env abi A B D T S I M then return (1 : UInt32)
    else
      let n := (l[4]!.toNat + 1) * (z[4]!.toNat + 1)
      let some e := RowSession.cascade env A B D T S n | return (1 : UInt32)
      if let some mode := abi then
        let some joined := RowSession.register e mode I T M (q[4]!.toNat+1)
          | return (1 : UInt32)
        if !RowSession.combine joined mode A B D T S I M then return (1 : UInt32)
    let tag : UInt8 := match abi with | none => 0 | some .sysv => 1 | some .windows => 2
    let mut reply := ByteArray.mk #[0x56,0x43,0x30,0x31,tag]
    for bytes in [l,z,r,q,p,img,rep] do
      reply := (reply.push bytes.size.toUInt8).push (bytes.size / 256).toUInt8
    output.write (reply ++ l ++ z ++ r ++ q ++ p ++ img ++ rep)
    output.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
