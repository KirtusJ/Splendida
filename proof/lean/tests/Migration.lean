import Splendida.MigrationSession

/- Skip the prefilter. In particular, changing an unused mode can leave
   each separate claim true while losing the common source identity. -/
open Lean Splendida
abbrev Data := Traverse.Bytes

private def always (v : UInt8) : Data :=
  [70,84,48,49,0,255,0,v]

private def cert : Data := [70,67,48,49,0,0,0,0]
private def codeMap : Data := [83,70,48,49,1,0,0]
private def image : Data := [
  0x49,0x89,0xf9,0x44,0x0f,0xb6,0xd2,0x89,0xf2,0x31,0xc0,
  0x85,0xd2,0x0f,0x84,21,0,0,0,0x45,0x0f,0xb6,0x01,
  0x45,0x31,0xc0,0x44,0x01,0xc0,
  0x49,0xff,0xc1,0xff,0xca,0x0f,0x85,0xeb,255,255,255,
  0x49,0xc1,0xe2,0x20,0x4c,0x09,0xd0,0xc3]

private def require (b : Bool) (what : String) : IO Unit := do
  unless b do throw (IO.userError what)


open Splendida.MigrationSession

def tiny (unused : UInt8) : Side :=
  ⟨.sysv, always 0,always 0,always unused,always 0,cert,image,codeMap,1,1⟩

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Splendida.Migration},{module := `Splendida.Rows}] {} 0
  let a := tiny 0
  let b := tiny 1
  require (quick a && quick b) "expected two valid candidates"
  let some e1 := stage e a `Splendida.OldProduct `Splendida.OldProgram
    | throw (IO.userError "first half")
  require (!finalStep e1 a a) "missing second proof"
  let some e2 := stage e1 b `Splendida.NewProduct `Splendida.NewProgram
    | throw (IO.userError "second half")
  require (!finalStep e2 a b) "mismatched policy"
  require (!finalStep e2 b a) "mismatched opposite policy"
  let some e3 := stage e1 a `Splendida.NewProduct `Splendida.NewProgram
    | throw (IO.userError "compatible second half")
  require (finalStep e3 a a) "missing valid proof"
  require (!finalStep e3 {a with abi := .windows} a) "first convention"
  require (!finalStep e3 a {a with abi := .windows}) "second convention"
  require (!finalStep e3 a {a with rep := codeMap ++ [0]}) "changed state map"
  require (!finalStep e3 a {a with image := image ++ [0]}) "changed body"
  require (!finalStep e3 a {a with mapping := cert ++ [0]}) "changed quotient"
  require (!finalStep e3 a b) "second source after proof"
  IO.println "literal transfer and nine negative kernel joins passed"
