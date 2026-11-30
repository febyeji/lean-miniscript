import Lean
import LeanMiniscript.Proofs

/-! Audit every project declaration in the proof library and its imports.
Use the declaring module so private helpers and declarations in other
namespaces are checked too. Fixture examples live in the test library. -/

open Lean

run_cmd do
  let env ← getEnv
  let standard := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some modIdx := env.getModuleIdxFor? name | continue
    unless `LeanMiniscript |>.isPrefixOf env.header.moduleNames[modIdx.toNat]! do continue
    count := count + 1
    let unexpected := (← collectAxioms name).filter (!standard.contains ·)
    unless unexpected.isEmpty do
      throwError "{name} depends on {unexpected}"
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Audited {count} proof-library declarations"
