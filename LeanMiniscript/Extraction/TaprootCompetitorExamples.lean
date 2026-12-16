import LeanMiniscript.Extraction.TaprootCompetitorProofs

namespace LeanMiniscript.Extraction.TaprootCompetitorExamples

open LeanMiniscript.Script LeanMiniscript.Bitcoin

private def tag : ByteArray := ⟨#[0x50]⟩
private def script : ByteArray := ⟨#[0x51]⟩

-- Only the framing and length matter here. Commitment verification is separate.
private def control (depth : Nat) : ByteArray :=
  ⟨#[0xc0]⟩ ++ ⟨Array.replicate (32 + 32 * depth) 0⟩

example : ScriptPathAnnex (control 0) (some tag) := by unfold ScriptPathAnnex; decide
example : ¬ScriptPathAnnex (control 0) (some ByteArray.empty) := by unfold ScriptPathAnnex; decide
example : ¬ScriptPathAnnex (control 0) (some script) := by unfold ScriptPathAnnex; decide

private def request (depth : Nat) (annex : Option ByteArray) :=
  scriptPathRequest [⟨#[1]⟩] script (control depth) annex ByteArray.empty

example : (request 0 none).validationWeight = 89 := by decide
example : (request 0 (some tag)).validationWeight = 91 := by decide
example : (request 1 (some tag)).validationWeight = 123 := by decide

-- A 253-byte annex has a three-byte CompactSize prefix.
example : (request 0 (some ⟨Array.replicate 253 0x50⟩)).validationWeight = 345 := by
  decide +kernel

-- The executor installs the tag even if the input was set up for the key path.
example (tx : Transaction) (spent : Array TxOutput) (i : Nat) :
    let ctx : TxContext := ⟨2, 0, 0, ByteArray.empty, .base, some ⟨tx, spent, i, none, .keyPath⟩⟩
    (coreTapscriptContext ctx (request 1 (some tag))).taproot =
      some ⟨tx, spent, i, some tag, .scriptPath script 0xc0 0xffffffff⟩ := rfl

end LeanMiniscript.Extraction.TaprootCompetitorExamples
