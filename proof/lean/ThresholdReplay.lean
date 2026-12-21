import Lean
import Splendida.ThresholdRecord

/- Replay a bounded batch of claims about inert bytes. The comparison is
   deliberately separate from the standalone Rust reader. Only a fully
   checked batch can be echoed. No submitted text enters the elaborator. -/
open Lean Splendida

private def kernel (env : Environment) (raw : Bytes) (forge : Bool := false) : Bool :=
  let arg := toExpr raw
  let goal := mkApp (mkConst ``Threshold.Claim) arg
  let premise := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool)
    (mkConst (if forge then ``Bool.false else ``Bool.true))
  let proof := mkApp2 (mkConst ``Threshold.checked) arg premise
  let decl := Declaration.thmDecl {
    name := `Splendida.Threshold.CheckedInput
    levelParams := []
    type := goal
    value := proof
  }
  -- No declarations are reused between judgments.
  match env.addDeclCore 200000000 decl none true with
  | .ok _ => true
  | .error _ => false

private def controls (env : Environment) : Bool :=
  let src : Bytes := [0x83,0xff,11,0x19,0xc0,0xf7,0xd8,0xc3]
  let yes := [0,10,0,0,0,2,0,0,0,0,0,0] ++ src
  let bad := [0,11,0,0,0,2,0,0,0,0,0,0] ++ src
  let less := [0,11,0,0,0,3,11,0,0,0,0,1] ++ src
  let other := [1,10,0,0,0,1,0,0,0,0,0,0] ++ src
  let unknown := [1,10,0,0,0,0,0,0,0,0,0,0] ++ src ++ [0]
  kernel env yes && kernel env less && kernel env other && kernel env unknown &&
    !(kernel env yes true) && !(kernel env bad) && !(kernel env (other ++ [0]))

private def limit := 512 * 45

private def frames (input : ByteArray) : Option (Array Bytes) := Id.run do
  let mut pos := 0
  let mut parts := #[]
  for _ in [:512] do
    if pos == input.size then return if pos == 0 then none else some parts
    let sz := input[pos]!.toNat
    let stop := pos + 1 + sz
    if sz < 12 || sz > 44 || stop > input.size then return none
    let raw := (input.extract (pos+1) stop).data.toList
    if (Threshold.request raw).isNone then return none
    parts := parts.push raw
    pos := stop
  return if pos == input.size then some parts else none

def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then return 3
  try
    let input ← IO.getStdin
    let output ← IO.getStdout
    if (← input.isTty) || (← output.isTty) then return (3 : UInt32)
    let mut raw := ByteArray.empty
    for _ in [:limit+1] do
      if raw.size > limit then return 2
      let chunk ← input.read (limit+1-raw.size).toUSize
      if chunk.isEmpty then break
      raw := raw ++ chunk
    if raw.size > limit then return 2
    let some records := frames raw | return 2
    -- A preliminary evaluation can only refuse. For a positive decision
    -- the kernel must justify each literal independently.
    for recd in records do
      if !Threshold.valid recd then return 1
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := `Splendida.ThresholdRecord}] {} 0
    if !controls env then return 4
    for recd in records do
      if !kernel env recd then return 4
    output.write raw
    output.flush
    return 0
  catch _ => return 3
