import Lean
import Splendida.CheckedRun

/- Construct a theorem for three inert byte snapshots. The evaluator is
   only an early rejection path. A positive answer needs kernel reduction
   of the exact check on the same literal inputs. -/
open Lean Splendida

private def kernel (env : Environment) (a : Traverse.Abi) (image table cert : Traverse.Bytes) : Bool :=
  let abi := match a with
    | .windows => mkConst ``Traverse.Abi.windows
    | .sysv => mkConst ``Traverse.Abi.sysv
  let args := #[abi, toExpr image, toExpr table, toExpr cert]
  let type := mkAppN (mkConst ``CheckedRun.Claim) args
  let premise := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst ``CheckedRun.sound) args) premise
  let decl := Declaration.thmDecl {
    name := `Splendida.CheckedFold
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
  let [name, tablePath, imagePath] := args | return 3
  let abi ← match name with
    | "sysv" => pure Traverse.Abi.sysv
    | "windows" => pure Traverse.Abi.windows
    | _ => return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let table ← snapshot tablePath 1024
    let image ← snapshot imagePath 154
    let cert ← receive input.read 22
    -- This replay driver limits proof size and recursion depth. The Rust
    -- checker and the formal statement have a larger, distinct domain.
    if table.size > 1024 || image.size > 154 || cert.size > 22 ||
        table.size < 5 || table[4]! ≥ 16 then return (2 : UInt32)
    let i := image.data.toList
    let t := table.data.toList
    let c := cert.data.toList
    if !Representation.check abi i t c then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.CheckedRun}] {} 0
    if !kernel env abi i t c then return (1 : UInt32)
    let tag : UInt8 := if abi = .sysv then 1 else 2
    let header := ByteArray.mk #[0x53,0x52,0x30,0x31,tag,image.size.toUInt8,
      table.size.toUInt8,(table.size/256).toUInt8,cert.size.toUInt8]
    output.write (header ++ image ++ table ++ cert)
    output.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
