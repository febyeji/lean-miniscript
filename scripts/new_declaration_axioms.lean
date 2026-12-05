import Lean

open Lean

/-- Check declarations owned by the requested module, including private helpers. -/
def auditModule (mod : Name) : IO Nat := do
  let env ← importModules #[{ module := mod }] {}
  let (count, _) ← (do
    let mut count := 0
    for (name, _) in env.constants do
      let some idx := env.getModuleIdxFor? name | continue
      unless env.header.moduleNames[idx.toNat]! == mod do continue
      let unexpected := (← collectAxioms name).filter fun ax =>
        ![``propext, ``Classical.choice, ``Quot.sound].contains ax
      unless unexpected.isEmpty do
        IO.eprintln s!"{name} depends on {unexpected}"
        count := count + 1
    pure count : CoreM Nat).toIO
      { fileName := "new_declaration_axioms", fileMap := default } { env }
  return count

def main (modules : List String) : IO Unit := do
  if modules.isEmpty then throw <| IO.userError "expected at least one module name"
  initSearchPath (← findSysroot)
  let counts ← modules.mapM (auditModule ·.toName)
  IO.println counts.sum
