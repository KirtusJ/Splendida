/- Lean 4.19 dependency audit for the optional library. Run from proof/lean.
   The environment records which constants are unsafe. An author can choose
   any spelling, including names that resemble implementation details. -/
import Lean
open Lean

namespace Audit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def discover : IO (Array Name) := do
  let mut names := #[`Splendida]
  for path in ← System.FilePath.walkDir "Splendida" do
    if path.extension == some "lean" then
      let pieces := (path.withExtension "").components
      let name := pieces.foldl Name.str Name.anonymous
      if names.contains name then throw <| IO.userError s!"module collision: {name}"
      names := names.push name
  if names.size < 2 then throw <| IO.userError "empty library"
  return names

def scan (env : Environment) (modules : Array Name) : IO UInt32 := do
  let mut roots : Array Name := #[]
  let mut excluded := 0
  for m in modules do
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"missing module: {m}"
    for name in env.header.moduleData[i.toNat]!.constNames do
      let some info := env.find? name | throw <| IO.userError s!"missing constant: {name}"
      if info.isUnsafe then
        excluded := excluded + 1
      else
        roots := roots.push name
  if roots.isEmpty then throw <| IO.userError "no logical roots"
  -- Shared visited set across roots. Dependencies themselves are unfiltered.
  let visit : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  IO.println s!"{modules.size} library modules, {roots.size} roots, {excluded} unsafe roots excluded"
  IO.println s!"axioms: {state.axioms.toList}"
  let extra := state.axioms.filter (!allowed.contains ·)
  unless extra.isEmpty do
    IO.eprintln s!"unexpected axioms: {extra.toList}"
    return 1
  return 0

end Audit

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modules ← Audit.discover
  let env ← importModules (modules.map fun m => { module := m }) {}
  Audit.scan env modules
