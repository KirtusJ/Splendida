import Lean
import Splendida

/- Optional kernel replay. Construct closed expressions in memory using only
   fixed constants and literal bytes. No submitted Lean source is elaborated. -/
open Lean Splendida

private def replay (env : Environment) (raw : Bytes) : Bool :=
  let bytes := toExpr raw
  let goal := mkApp (mkConst `Splendida.PacketClaim) bytes
  let thm := mkApp (mkConst `Splendida.acceptedIff) bytes
  let eqn := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Splendida.Decision)
    (mkApp (mkConst `Splendida.review) bytes) (mkConst `Splendida.Decision.accept)
  let accept := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Splendida.Decision)
    (mkConst `Splendida.Decision.accept)
  let term := mkApp4 (mkConst `Iff.mp) eqn goal thm accept
  let decl := Declaration.thmDecl {
    name := `Splendida.CheckedRequest
    levelParams := []
    type := goal
    value := term
  }
  match env.addDeclCore 200000000 decl none true with
  | .ok _ => true
  | .error _ => false

def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let mut data := ByteArray.empty
    for _ in [:21] do
      if data.size ≥ 21 then break
      let more ← input.read (21 - data.size).toUSize
      if more.isEmpty then break
      data := data ++ more
    let raw := data.data.toList
    -- A computed refusal can only deny the request. Every positive answer
    -- still requires the kernel to accept a proof for these literal bytes.
    match unpack raw with
    | none => return (2 : UInt32)
    | some (_, code) =>
      if (decode code).isNone then return (2 : UInt32)
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida}] {} 0
    if !replay env raw then return (1 : UInt32)
    output.write data
    output.flush
    return (0 : UInt32)
  catch _ => return (3 : UInt32)
