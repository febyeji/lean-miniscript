import LeanMiniscript.Bitcoin.LegacySighash
import LeanMiniscript.Bitcoin.TaprootSighash
import LeanMiniscript.TestSupport.Hex

namespace LeanMiniscript.Bitcoin.SighashExamples

open LeanMiniscript.TestSupport

private def input (tag : UInt8) (sequence : UInt32) : TxInput :=
  { previousOutput := ⟨⟨Array.replicate 32 tag⟩, tag.toUInt32 - 1⟩, sequence }

private def spent (amount : UInt64) : TxOutput :=
  ⟨amount, hex "512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"⟩

private def output (amount : UInt64) : TxOutput := ⟨amount, hex "51"⟩

private def base : TaprootSigHashContext :=
  { transaction := ⟨2, #[input 1 7, input 2 8], #[output 1000, output 2000], 0⟩
    spentOutputs := #[spent 5000, spent 6000]
    inputIndex := 0
    annex := some (hex "50aa") }

private def v0 (ctx : TaprootSigHashContext) (mode : UInt8) :=
  witnessV0SignatureHash ctx.transaction ctx.inputIndex (hex "51")
    ctx.spentOutputs[ctx.inputIndex]!.amount mode.toUInt32

private def same {ε : Type} (a b : Except ε ByteArray) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | _, _ => false

private def agrees (ctx : TaprootSigHashContext) (mode : UInt8) : Bool :=
  same (v0 base mode) (v0 ctx mode) &&
  same (taprootSignatureMessage base mode) (taprootSignatureMessage ctx mode) &&
  same (taprootSignatureHash base mode) (taprootSignatureHash ctx mode)

#guard agrees { base with transaction := { base.transaction with outputs := #[] } } 2
#guard agrees { base with transaction := { base.transaction with outputs := #[output 1000] } } 3

-- Replace the other input and its prevout, then move the signed pair.
private def replaced : TaprootSigHashContext :=
  { base with transaction := { base.transaction with inputs := #[input 1 7, input 3 9] }
              spentOutputs := #[spent 5000, spent 7000] }

#guard [0x81, 0x82, 0x83].all (agrees replaced)
#guard agrees { replaced with transaction := { replaced.transaction with outputs := #[] } } 0x82
#guard agrees { base with
  transaction := { base.transaction with
    inputs := #[input 2 8, input 1 7], outputs := #[output 2000, output 1000] }
  spentOutputs := #[spent 6000, spent 5000], inputIndex := 1 } 0x83

-- Change only the second nSequence. Expected bytes computed independently
-- with Python hashlib and little-endian integer encodings.
private def changed : TaprootSigHashContext :=
  { base with transaction := { base.transaction with inputs := #[input 1 7, input 2 9] } }

#guard same (v0 base 3) (v0 changed 3)
#guard same (v0 base 3) (.ok (hex "cb1b3653dc01e9099beffffd48016c331c20e59a035c4663524607dcb163abfa"))
#guard hashSequences base.transaction == hex "1cfabff28e4788390030eddd710ec196f96ce7f238232080522f0d1e6a70024e"
#guard hashSequences changed.transaction == hex "ef625285013a1c3431e6257c3eeaa70209898b85e918d0f7a825a25d286e87b2"
#guard same (taprootSignatureHash base 3)
  (.ok (hex "a1cd3369567e94227c8566079531fc8a49fad8294b4778a937e4ba093feb2651"))
#guard same (taprootSignatureHash changed 3)
  (.ok (hex "0c04e800d8ec5eecf02511ff46bb4bba8dfa14582b4cb2873141aeaaa515065c"))

private def missing : TaprootSigHashContext :=
  { base with transaction := { base.transaction with outputs := #[] } }

#guard same (v0 missing 3) (.ok (hex "8f29abc2b3ceb1f9593dfb3f95a802ae340464ba673c8861de2fb94372ac14dd"))
#guard [3, 0x83].all fun mode =>
  match taprootSignatureHash missing mode with
  | .error .missingSingleOutput => true
  | _ => false

end LeanMiniscript.Bitcoin.SighashExamples
