import Lean

open Lean

/- Check the executable facade and each Lake executable independently,
since the entry points define their own `main` declarations. -/
run_cmd do
  let roots := #[`LeanMiniscript, `LeanMiniscript.Extraction.BitcoinCoreAuditMain,
    `LeanMiniscript.Extraction.CoreDifferentialMain, `LeanMiniscript.Extraction.ScriptCliMain, `LeanMiniscript.PolicyCliMain,
    `LeanMiniscript.PsbtCliMain]
  for root in roots do
    let env ← importModules #[{ module := root }] {}
    if let some mod := env.header.moduleNames.find? (fun name => `Mathlib |>.isPrefixOf name) then
      throwError "{root} imports {mod}"
  logInfo m!"Checked Mathlib isolation for {roots.size} runtime roots"
