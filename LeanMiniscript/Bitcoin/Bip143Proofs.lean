import LeanMiniscript.Bitcoin.LegacySighash

namespace LeanMiniscript.Bitcoin

/-! Witness-v0 signing against the ten serialized fields of BIP143.
The specification shares the wire encoders and double SHA256 with the
executor. It builds each component from an ordered list of fields. -/

namespace Bip143

private def concat (fields : List ByteArray) := fields.foldr (· ++ ·) ByteArray.empty

private def uintLE (width n : Nat) : ByteArray := ⟨(unsignedLE width n).toArray⟩

private def hashFields (fields : List ByteArray) := doubleSHA256 (concat fields)

/-- Signing preimage in BIP143 field order. The two errors describe the
Lean transaction representation's input-index and outpoint-width checks. -/
def signatureMessage (tx : Transaction) (index : Nat) (scriptCode : ByteArray)
    (amount : UInt64) (hashType : UInt32) : Except LegacySighashError ByteArray := do
  let some input := tx.inputs[index]? | throw .inputIndex
  if tx.inputs.any (fun i => i.previousOutput.txid.size != 32) then throw .outpointHashSize
  let mode := hashType &&& 0x1f
  let single := mode == 3
  let noneMode := mode == 2
  let allInputs := hashType &&& 0x80 == 0
  let zero : ByteArray := ⟨Array.replicate 32 0⟩
  let prevouts := if allInputs then
    hashFields (tx.inputs.toList.map (fun i => serializeOutPoint i.previousOutput)) else zero
  let sequences := if allInputs && !single && !noneMode then
    hashFields (tx.inputs.toList.map (fun i => uintLE 4 i.sequence.toNat)) else zero
  let outputs := if single then
    (tx.outputs[index]?.map (fun o => doubleSHA256 (serializeTxOutput o))).getD zero
    else if noneMode then zero else hashFields (tx.outputs.toList.map serializeTxOutput)
  return concat [uintLE 4 tx.version.toNat, prevouts, sequences, serializeOutPoint input.previousOutput,
    serializeByteVector scriptCode, uintLE 8 amount.toNat, uintLE 4 input.sequence.toNat, outputs,
    uintLE 4 tx.locktime.toNat, uintLE 4 hashType.toNat]

private theorem foldFields {α : Type} (xs : Array α) (field : α → ByteArray) :
    xs.foldl (fun bytes x => bytes ++ field x) ByteArray.empty = concat (xs.toList.map field) := by
  suffices ∀ (items : List α) (acc : ByteArray),
      items.foldl (fun bytes x => bytes ++ field x) acc = acc ++ concat (items.map field) by
    rw [← Array.foldl_toList, this, ByteArray.empty_append]
  intro items
  induction items with
  | nil => simp [concat]
  | cons x xs ih => simp [concat, ih, ByteArray.append_assoc]

private theorem uintLE_append (n m a b : Nat) :
    ByteArray.mk ((unsignedLE n a ++ unsignedLE m b).toArray) =
      uintLE n a ++ uintLE m b := by
  ext1
  simp [uintLE]

/-- For every 32-bit hash type the witness-v0 signing digest is double
SHA256 of the BIP143 message, with the same errors for malformed inputs. -/
theorem witnessV0SignatureHash_eq (tx : Transaction) (index : Nat) (scriptCode : ByteArray)
    (amount : UInt64) (hashType : UInt32) :
    witnessV0SignatureHash tx index scriptCode amount hashType =
      (signatureMessage tx index scriptCode amount hashType).map doubleSHA256 := by
  by_cases hi : index < tx.inputs.size
  · by_cases bad : tx.inputs.any (fun i => i.previousOutput.txid.size != 32) = true
    · simp [witnessV0SignatureHash, validateLegacyTransaction, signatureMessage, hi,
        Nat.not_le.mpr hi, bad, bind, Except.bind, Except.map,
        throw, throwThe, MonadExceptOf.throw]
    have mask : (hashType &&& 0x1f).toNat = hashType.toNat % 32 := by
      rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 5
    have mode (n : UInt32) : ((hashType &&& 0x1f) == n) = (hashType.toNat % 32 == n.toNat) := by
      rw [← mask, Bool.eq_iff_iff]
      simp only [beq_iff_eq, UInt32.toNat_inj]
    simp only [witnessV0SignatureHash, validateLegacyTransaction, signatureMessage, hi,
      Nat.not_le.mpr hi, bad, Array.getElem?_eq_getElem, getElem!_pos, ↓reduceIte, Bool.false_eq_true,
      bind, Except.bind, pure, Except.pure, Except.map, foldFields, hashFields, mode, uintLE_append]
    by_cases out : index < tx.outputs.size <;>
      by_cases acp : hashType &&& 0x80 = 0 <;>
      by_cases single : hashType.toNat % 32 = 3 <;>
      by_cases noOut : hashType.toNat % 32 = 2 <;>
      simp [*, concat, uintLE, ByteArray.append_assoc, getElem!_pos] <;> first | rfl | omega
  · simp [witnessV0SignatureHash, validateLegacyTransaction, signatureMessage, Nat.le_of_not_gt hi,
      hi, bind, Except.bind, Except.map, throw, throwThe, MonadExceptOf.throw]

end Bip143
end LeanMiniscript.Bitcoin
