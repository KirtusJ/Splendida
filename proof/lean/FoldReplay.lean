import Lean
import Splendida.CheckedRun
import Splendida.RegisterProof
import Splendida.Observation

/- Construct a theorem for three inert byte snapshots. The evaluator is
   only an early rejection path. A positive answer needs kernel reduction
   of the exact check on the same literal inputs. -/
open Lean Splendida

private inductive Mode where
  | full
  | register
  | equal
  | different

private def Mode.limit : Mode → Nat
  | .full | .register => 22
  | .equal => 40
  | .different => 37

private def Mode.imageLimit : Mode → Nat
  | .register => 234
  | _ => 154

private def Mode.tag : Mode → UInt8
  | .register => 0x56   -- SV01
  | .full => 0x52       -- SR01
  | .equal => 0x51      -- SQ01
  | .different => 0x58  -- SX01

private def Mode.accepts : Mode → Traverse.Abi → Traverse.Bytes →
    Traverse.Bytes → Traverse.Bytes → Bool
  | .full => Representation.check
  | .register => RegisterProof.check
  | .equal => Observation.check .equal
  | .different => Observation.check .different

private def kernel (mode : Mode) (env : Environment) (a : Traverse.Abi) (image table cert : Traverse.Bytes) : Bool :=
  let abi := match a with
    | .windows => mkConst ``Traverse.Abi.windows
    | .sysv => mkConst ``Traverse.Abi.sysv
  let common := #[abi, toExpr image, toExpr table, toExpr cert]
  let (claim, sound, args) := match mode with
    | .register => (``RegisterProof.Claim, ``RegisterProof.sound, common)
    | .full => (``CheckedRun.Claim, ``CheckedRun.sound, common)
    | .equal => (``Observation.Claim, ``Observation.sound,
        #[mkConst ``Observation.Verdict.equal] ++ common)
    | .different => (``Observation.Claim, ``Observation.sound,
        #[mkConst ``Observation.Verdict.different] ++ common)
  let type := mkAppN (mkConst claim) args
  let premise := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let value := mkApp (mkAppN (mkConst sound) args) premise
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
  let (mode, rest) ← match args with
    | [_,_,_] => pure (Mode.full, args)
    | "er01" :: rest => pure (Mode.register, rest)
    | "counts" :: rest => pure (Mode.equal, rest)
    | "witness" :: rest => pure (Mode.different, rest)
    | _ => return 3
  let [name, tablePath, imagePath] := rest | return 3
  let abi ← match name with
    | "sysv" => pure Traverse.Abi.sysv
    | "windows" => pure Traverse.Abi.windows
    | _ => return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let table ← snapshot tablePath 1024
    let image ← snapshot imagePath mode.imageLimit
    let cert ← receive input.read mode.limit
    -- This replay driver limits proof size and recursion depth. The Rust
    -- checker and the formal statement have a larger, distinct domain.
    if table.size > 1024 || image.size > mode.imageLimit || cert.size > mode.limit ||
        table.size < 5 || table[4]! ≥ 16 then return (2 : UInt32)
    let i := image.data.toList
    let t := table.data.toList
    let c := cert.data.toList
    if !mode.accepts abi i t c then return (1 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.CheckedRun},
      {module := `Splendida.RegisterProof}, {module := `Splendida.Observation}] {} 0
    if !kernel mode env abi i t c then return (1 : UInt32)
    let tag : UInt8 := if abi = .sysv then 1 else 2
    let header := ByteArray.mk #[0x53,mode.tag,0x30,0x31,tag,image.size.toUInt8,
      table.size.toUInt8,(table.size/256).toUInt8,cert.size.toUInt8]
    output.write (header ++ image ++ table ++ cert)
    output.flush
    return (match mode with | .different => 4 | _ => 0 : UInt32)
  catch _ => return (3 : UInt32)
