import Lean
import LeanMiniscript.Extraction.LegacyKeyChoiceProofs
import LeanMiniscript.Extraction.LegacyThresholdProofs
import LeanMiniscript.Extraction.LegacyTypedRowProofs

/-! Count whole-profile and key-template claims for the project
extension outside BIP379. Each proof must have the exact target, fragment
domain and property and must use only the three permitted axioms. -/

open Lean Lean.Meta LeanMiniscript.Miniscript.Legacy

private def constructors (env : Environment) (type : Name) : IO (List Name) := do
  let some (.inductInfo info) := env.find? type | throw (IO.userError s!"unknown enumeration {type}")
  return info.ctors

private def inspectProof (scope target propertyName : Name) : MetaM (Bool × Name) := do
  let suffix := propertyName.getString!.capitalize
  let root := `LeanMiniscript.Miniscript.Legacy
  let (name, term) := if scope != ``Scope.whole then
    let n := root.str (scope.getString! ++ suffix)
    (n, mkApp (mkConst n) (mkConst target))
  else
    let n := root.str (target.getString! ++ suffix)
    (n, mkConst n)
  let some info := (← getEnv).find? name | return (false, name)
  unless info matches .thmInfo _ do throwError "{name} is not a theorem"
  let expected := mkApp3 (mkConst ``Obligation) (mkConst scope) (mkConst target) (mkConst propertyName)
  unless ← isDefEq (← inferType term) expected do throwError "{name} does not prove {expected}"
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  unless (← collectAxioms name).all (standard.contains ·) do throwError "nonstandard axiom in {name}"
  return (true, name)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanMiniscript.Extraction.LegacyKeyChoiceProofs },
    { module := `LeanMiniscript.Extraction.LegacyThresholdProofs },
    { module := `LeanMiniscript.Extraction.LegacyTypedRowProofs }] {}
  let targets ← constructors env ``Target
  let properties ← constructors env ``Property
  let mut exitCode : UInt32 := 0
  for scope in ← constructors env ``Scope do
    let mut proved := 0
    for t in targets do
      for p in properties do
        let ((found, name), _) ← ((inspectProof scope t p).run' {}).toIO
          { fileName := "legacy_miniscript_obligations", fileMap := default } { env }
        if found then proved := proved + 1
        if scope == ``Scope.whole && !found && (t == ``Target.bare || p != ``Property.standardCanonicalNonMalleability) then
          exitCode := 1
        if args.contains "--list" then
          IO.println s!"{if found then "proved" else "missing"} {scope.getString!} {t.getString!} {p.getString!} {name}"
    let total := targets.length * properties.length
    IO.println s!"{scope.getString!} {proved}/{total}"
    if scope != ``Scope.whole && proved != total then exitCode := 1
  return exitCode
