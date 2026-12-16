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

-- Opaque callbacks have definitions, so collectAxioms alone cannot detect
-- a native transaction theorem that still uses the default interpretation.
open LeanMiniscript.Extraction.NativeTransaction in
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut pending := [``Spend.satisfaction, ``Spend.dissatisfaction, ``Spend.resources, ``Spend.unique,
    ``Spend.satisfactionAtLeaf, ``Spend.uniqueAtLeafWithAnnex, ``Spend.uniqueAtLeaf,
    ``Spend.competingScriptPath_iff, ``Spend.competingKeyPath_iff,
    ``Spend.emptyCompetitor_rejected].map ([·])
  while let path :: rest := pending do
    pending := rest
    let decl := path.head!
    if seen.contains decl then continue
    seen := seen.insert decl
    let some idx := env.getModuleIdxFor? decl | continue
    unless `LeanMiniscript |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if decl == ``LeanMiniscript.Script.abstractPrimitives || (`LeanMiniscript.Script.Abstract).isPrefixOf decl then
      throwError "Native transaction proof uses the abstract model: {path.reverse}"
    let some info := env.find? decl | continue
    let mut deps := info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then deps := deps ++ value.getUsedConstants
    if let .inductInfo ind := info then deps := deps ++ ind.ctors.toArray
    pending := deps.toList.map (· :: path) ++ pending
  logInfo "Audited primitive dependencies of the native transaction theorems"
