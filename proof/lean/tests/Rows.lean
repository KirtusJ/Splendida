import Splendida.RowSession

/- Test the kernel construction itself without a prior evaluator filter.
   Two one-state policies of equal size differ on every byte. -/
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

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Splendida.Rows}] {} 0
  let zeroBit := always 0
  let yes := always 1
  let cascade := RowSession.cascade e zeroBit zeroBit yes zeroBit cert
  let register := fun env => RowSession.register env .sysv image zeroBit codeMap
  for n in [0,2] do
    require (cascade n).isNone "wrong product size"
    require (register e n).isNone "wrong register size"
  require (RowSession.cascade e zeroBit yes zeroBit zeroBit cert 1).isNone "wrong branch"
  require (RowSession.register e .sysv image yes codeMap 1).isNone "wrong program"
  let some t := cascade 1 | throw (IO.userError "composition failed")
  let some joined := register t 1 | throw (IO.userError "register failed")
  require (RowSession.combine joined .sysv zeroBit zeroBit yes zeroBit cert image codeMap) "join"
  require (!RowSession.combine joined .windows zeroBit zeroBit yes zeroBit cert image codeMap) "ABI change"
  require (!RowSession.combine joined .sysv zeroBit zeroBit yes yes cert image codeMap) "table change"
  require (!RowSession.combine joined .sysv zeroBit zeroBit zeroBit zeroBit cert image codeMap) "unused branch change"
  -- Both claims separately pass but their intermediate policies differ.
  let some other := RowSession.cascade e zeroBit yes zeroBit yes cert 1 | throw (IO.userError "other")
  let some mismatch := register other 1 | throw (IO.userError "other register")
  require (!RowSession.combine mismatch .sysv zeroBit yes zeroBit yes cert image codeMap) "wrong pivot"
  require (!RowSession.combine mismatch .sysv zeroBit yes zeroBit zeroBit cert image codeMap) "wrong pivot 2"
  IO.println "kernel coverage, substitution and join tests passed"
