import Lean
import Splendida.Rows

/-! Kernel construction, independent of the optional input precheck.
    The final proof mentions closed literals only. Each intermediate prefix
    is itself a checked theorem, private to this in-memory environment. -/
namespace Splendida.RowSession
open Lean

private def reflTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def submit (budget : USize) (env : Environment) (name : Name) (type value : Expr) :
    Option Environment :=
  let decl := Declaration.thmDecl {name,levelParams := [],type,value}
  match env.addDeclCore budget decl none true with
  | .ok e => some e
  | .error _ => none

/-- There must be exactly n true rows of the same closed predicate.
    The last application checks the asserted dimension and header. -/
private def rows (budget : USize) (ev : Environment) (stem test doneName claim : Name)
    (args : Array Expr) (n : Nat) : Option Environment := do
  let p := mkAppN (mkConst test) args
  let mut env := ev
  let mut h := mkApp (mkConst ``Rows.empty) p
  for i in [:n] do
    let name := Name.num stem i
    let ty := mkApp2 (mkConst ``Rows.Prefix) p (toExpr (i+1))
    let proof := mkApp4 (mkConst ``Rows.grow) p (toExpr i) h reflTrue
    env ← submit budget env name ty proof
    h := mkConst name
  let conclusion := mkAppN (mkConst claim) args
  let proof := mkApp3 (mkAppN (mkConst doneName) args) (toExpr n) reflTrue h
  submit budget env stem conclusion proof

def exprAbi (abi : Traverse.Abi) : Expr :=
  match abi with
  | .sysv => mkConst ``Traverse.Abi.sysv
  | .windows => mkConst ``Traverse.Abi.windows

def registerAt (budget : USize) (stem : Name) (env : Environment) (abi : Traverse.Abi)
    (image target map : Traverse.Bytes) (n : Nat) : Option Environment :=
  rows budget env stem ``Rows.registerRow ``Rows.registerDone
    ``RegisterProof.Claim #[exprAbi abi, toExpr image, toExpr target, toExpr map] n

def register := registerAt 50000000 `Splendida.ProposedRegister

def cascadeAt (budget : USize) (stem : Name) (env : Environment) (a b d t w : Traverse.Bytes) (n : Nat) :
    Option Environment :=
  rows budget env stem ``Rows.cascadeRow ``Rows.cascadeDone
    ``Cascade.Claim #[toExpr a, toExpr b, toExpr d, toExpr t, toExpr w] n

def cascade := cascadeAt 50000000 `Splendida.ProposedCascade

def combine (env : Environment) (abi : Traverse.Abi)
    (a b d t w image map : Traverse.Bytes) : Bool :=
  let args := #[exprAbi abi, toExpr a, toExpr b, toExpr d, toExpr t,
                toExpr w, toExpr image, toExpr map]
  let ty := mkAppN (mkConst ``CascadeBridge.Claim) args
  let val := mkApp2 (mkAppN (mkConst ``CascadeBridge.join) args)
    (mkConst `Splendida.ProposedCascade) (mkConst `Splendida.ProposedRegister)
  (submit 50000000 env `Splendida.JoinedCascade ty val).isSome

end Splendida.RowSession
