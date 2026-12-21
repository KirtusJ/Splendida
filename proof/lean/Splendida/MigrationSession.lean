import Splendida.Migration
import Splendida.RowSession

/-! Reconstruct both proofs in one kernel environment. No file code is imported. -/
namespace Splendida.MigrationSession
open Lean Traverse

structure Side where
  abi : Abi
  l : Bytes
  low : Bytes
  high : Bytes
  table : Bytes
  mapping : Bytes
  image : Bytes
  rep : Bytes
  pairs : Nat
  classes : Nat

/-- Exact copy of the joined form of VC01. Framing does not confer trust. -/
def parse (raw : ByteArray) : Option Side := do
  guard (19 ≤ raw.size && raw.size ≤ 4394)
  guard ((raw.extract 0 4).data == "VC01".toUTF8.data)
  let mode ← match raw[4]! with
    | 1 => some Abi.sysv
    | 2 => some Abi.windows
    | _ => none
  let mut pos := 19
  let mut xs : Array ByteArray := #[]
  for i in [:7] do
    let n := raw[5+2*i]!.toNat + 256 * raw[6+2*i]!.toNat
    let cap := if i < 4 then 1024 else if i == 4 then 23 else if i == 5 then 234 else 22
    guard (n > 0 && n ≤ cap && pos+n ≤ raw.size)
    let part := raw.extract pos (pos+n)
    if i < 4 then
      guard (part.size ≥ 5 && part[4]! < 16)
    xs := xs.push part
    pos := pos+n
  guard (pos == raw.size)
  let n := (xs[0]![4]!.toNat+1) * (xs[1]![4]!.toNat+1)
  guard (n ≤ 16)
  let get := fun i : Nat => xs[i]!.data.toList
  return ⟨mode,get 0,get 1,get 2,get 3,get 4,get 5,get 6,n,xs[3]![4]!.toNat+1⟩

def quick (s : Side) : Bool :=
  Cascade.check s.l s.low s.high s.table s.mapping &&
    RegisterProof.check s.abi s.image s.table s.rep

/- Two complete proofs in one thread. This doubles the single-replay
   ceiling and keeps kernel checking enabled for every declaration. -/
private def budget : USize := 100000000

def stage (env : Environment) (s : Side) (fc reg : Name) : Option Environment := do
  let e ← RowSession.cascadeAt budget fc env s.l s.low s.high s.table s.mapping s.pairs
  RowSession.registerAt budget reg e s.abi s.image s.table s.rep s.classes

/-- The second pair of proofs must use the same three source tables. The
    joint theorem itself checks this, even if the early comparison is omitted. -/
def finalStep (env : Environment) (a b : Side) : Bool :=
  let args := #[RowSession.exprAbi a.abi,RowSession.exprAbi b.abi,
    toExpr a.l,toExpr a.low,toExpr a.high,
    toExpr a.table,toExpr a.mapping,toExpr a.image,toExpr a.rep,
    toExpr b.l,toExpr b.low,toExpr b.high,
    toExpr b.table,toExpr b.mapping,toExpr b.image,toExpr b.rep]
  let refl := fun xs : Bytes => mkApp2 (mkConst ``Eq.refl [.succ .zero])
    (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) (toExpr xs)
  let type := mkAppN (mkConst ``Migration.Anchored) args
  let facts := mkApp4 (mkAppN (mkConst ``Migration.anchor) args)
    (mkConst `Splendida.OldProduct) (mkConst `Splendida.OldProgram)
    (mkConst `Splendida.NewProduct) (mkConst `Splendida.NewProgram)
  let value := mkApp3 facts (refl a.l) (refl a.low) (refl a.high)
  let decl := Declaration.thmDecl {name := `Splendida.LiteralHandoff,levelParams := [],type,value}
  match env.addDeclCore budget decl none true with
  | .ok _ => true
  | .error _ => false

def construct (env : Environment) (a b : Side) : Bool := Id.run do
  let some e := stage env a `Splendida.OldProduct `Splendida.OldProgram | return false
  let some e' := stage e b `Splendida.NewProduct `Splendida.NewProgram | return false
  return finalStep e' a b
end Splendida.MigrationSession
