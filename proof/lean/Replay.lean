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
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Splendida}] {} 0
  let input ← IO.getStdin
  let mut data := ByteArray.empty
  for _ in [:21] do
    if data.size ≥ 21 then break
    let more ← input.read (21 - data.size).toUSize
    if more.isEmpty then break
    data := data ++ more
  if data.size > 20 || data.size < 16 then return 2
  if !replay env data.data.toList then return 1
  let out ← IO.getStdout
  out.write data
  out.flush
  return 0
