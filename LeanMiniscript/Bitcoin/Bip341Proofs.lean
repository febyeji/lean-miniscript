import LeanMiniscript.Bitcoin.SighashFields
import LeanMiniscript.Bitcoin.TaprootSighash

namespace LeanMiniscript.Bitcoin.Bip341

open SighashFields

private def hashFields (fields : List ByteArray) := LeanHash160.SHA256.hash (concat fields)

private def permitted (h : UInt8) := [0, 1, 2, 3, 0x81, 0x82, 0x83].contains h
private def commitsAllOutputs (h : UInt8) := [0, 1, 0x81].contains h
private def commitsSingleOutput (h : UInt8) := [3, 0x83].contains h
private def commitsOneInput (h : UInt8) := h &&& 0x80 != 0

private def pathFields : TaprootSpendPath → List ByteArray
  | .keyPath => []
  | .scriptPath script ver pos =>
    [taggedHash "TapLeaf" (⟨#[ver]⟩ ++ serializeByteVector script), ⟨#[0]⟩, uintLE 4 pos.toNat]

private def spendByte : TaprootSpendPath → Option ByteArray → UInt8
  | .keyPath, none => 0
  | .keyPath, some _ => 1
  | .scriptPath .., none => 2
  | .scriptPath .., some _ => 3

/-- Epoch zero, the BIP341 common signing message and the BIP342 extension
in wire order. The public API's alignment, index, annex and leaf checks
run before the field selection. Each component hash serializes a list of
fields without a vector-length prefix. -/
def signatureMessage (ctx : TaprootSigHashContext) (h : UInt8) : Except SighashError ByteArray := do
  if !permitted h then throw .invalidHashType
  validateTaprootContext ctx
  let tx := ctx.transaction
  let index := ctx.inputIndex
  let outputFields ← if commitsSingleOutput h then
      match tx.outputs[index]? with
      | none => throw .missingSingleOutput
      | some o => pure [LeanHash160.SHA256.hash (serializeTxOutput o)]
    else pure []
  let input := tx.inputs[index]!
  let aggregates := if commitsOneInput h then [] else
    [hashFields (tx.inputs.toList.map (fun i => serializeOutPoint i.previousOutput)),
     hashFields (ctx.spentOutputs.toList.map (fun o => uintLE 8 o.amount.toNat)),
     hashFields (ctx.spentOutputs.toList.map (fun o => serializeByteVector o.scriptPubKey)),
     hashFields (tx.inputs.toList.map (fun i => uintLE 4 i.sequence.toNat))]
  let outputs := if commitsAllOutputs h then [hashFields (tx.outputs.toList.map serializeTxOutput)] else []
  let current := if commitsOneInput h then
    [serializeOutPoint input.previousOutput, serializeTxOutput ctx.spentOutputs[index]!, uintLE 4 input.sequence.toNat]
    else [uintLE 4 index]
  let annex := ctx.annex.toList.map (fun a => LeanHash160.SHA256.hash (serializeByteVector a))
  return concat ([⟨#[0, h]⟩, uintLE 4 tx.version.toNat, uintLE 4 tx.locktime.toNat] ++
    aggregates ++ outputs ++ [⟨#[spendByte ctx.spendPath ctx.annex]⟩] ++ current ++
    annex ++ outputFields ++ pathFields ctx.spendPath)

private theorem modes (h : UInt8) :
    validTaprootHashType h = permitted h ∧
    (permitted h = true →
      (taprootOutputType h == 1) = commitsAllOutputs h ∧
      (taprootOutputType h == 3) = commitsSingleOutput h ∧
      taprootAnyoneCanPay h = commitsOneInput h) := by
  constructor
  · rw [Bool.eq_iff_iff]
    simp [validTaprootHashType, permitted, or_assoc]
  · intro ok
    simp [permitted] at ok
    rcases ok with h | h | h | h | h | h | h <;> subst_vars <;> decide

private theorem spend_eq (p : TaprootSpendPath) (a : Option ByteArray) :
    UInt8.ofNat (2 * p.extensionFlag + if a.isSome then 1 else 0) = spendByte p a := by
  cases p <;> cases a <;> rfl

private theorem extension_eq (p : TaprootSpendPath) : p.extension = concat (pathFields p) := by
  cases p <;> simp [TaprootSpendPath.extension, pathFields, tapleafHash, uintLE, concat, ByteArray.append_assoc]

/-- Exact signing bytes and setup errors for both spend paths and every
hash-type byte, including DEFAULT and SINGLE without a matching output. -/
theorem taprootSignatureMessage_eq (ctx : TaprootSigHashContext) (h : UInt8) :
    taprootSignatureMessage ctx h = signatureMessage ctx h := by
  obtain ⟨legal, select⟩ := modes h
  unfold taprootSignatureMessage signatureMessage
  rw [legal]
  cases ok : permitted h with
  | false => rfl
  | true =>
    obtain ⟨allOutputs, single, acp⟩ := select ok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, allOutputs, single, acp]
    cases validateTaprootContext ctx with
    | error => rfl
    | ok u =>
      cases u
      simp only [bind, Except.bind, pure, Except.pure, uintLE_append, spend_eq, extension_eq,
        hashPrevouts, hashSequences, hashAmounts, hashScriptPubKeys, hashOutputs, foldFields, hashFields]
      cases commitsOneInput h <;> cases commitsAllOutputs h <;> cases commitsSingleOutput h <;>
        cases ctx.annex <;> by_cases bound : ctx.inputIndex < ctx.transaction.outputs.size <;>
        simp (disch := omega) [*, concat, uintLE, serializeTxOutput, ByteArray.append_assoc,
          getElem!_pos, Nat.not_le, throw, throwThe, MonadExceptOf.throw]

theorem taprootSignatureHash_eq (ctx : TaprootSigHashContext) (h : UInt8) :
    taprootSignatureHash ctx h = (signatureMessage ctx h).map (taggedHash "TapSighash") := by
  rw [taprootSignatureHash, taprootSignatureMessage_eq]

end LeanMiniscript.Bitcoin.Bip341
