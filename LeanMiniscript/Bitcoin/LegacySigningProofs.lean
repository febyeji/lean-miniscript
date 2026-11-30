import LeanMiniscript.Bitcoin.Deserialization
import LeanMiniscript.Bitcoin.SighashFields

namespace LeanMiniscript.Bitcoin.LegacySigning

open SighashFields

/-! Field specification for Core's CTransactionSignatureSerializer. The
scriptCode is the suffix supplied by the calling signature opcode, after
its BASE signature deletions. -/

private inductive Span where
  | separator
  | copy (following : Nat)
  | truncated (header : Nat)

/-- Bytes following the opcode that GetOp consumes. A failed push stops
after the opcode or its fully read length field. -/
private def readSpan (bytes : ByteArray) (pos : Nat) : Span :=
  let op := bytes[pos]!.toNat
  if op = 0xab then .separator
  else if op > 0x4e then .copy 0
  else
    let width := if op < 76 then 0 else if op = 76 then 1 else if op = 77 then 2 else 4
    let payload := pos + 1 + width
    if payload > bytes.size then .truncated 0
    else
      let n := if width = 0 then op else decodeLE (bytes.extract (pos + 1) payload).data.toList
      if payload + n > bytes.size then .truncated width else .copy (width + n)

private def spans (bytes : ByteArray) (pos : Nat) : List (Option ByteArray) :=
  if pos < bytes.size then
    match readSpan bytes pos with
    | .separator => none :: spans bytes (pos + 1)
    | .copy n => some (bytes.extract pos (pos + 1 + n)) :: spans bytes (pos + 1 + n)
    | .truncated n => [some (bytes.extract pos (pos + 1 + n))]
  else []
termination_by bytes.size - pos
decreasing_by all_goals omega

/-- Count separator opcodes for the declared size, then emit the bytes of
all other spans, including the consumed header of a final truncated push. -/
def scriptField (script : ByteArray) : ByteArray :=
  let parts := spans script 0
  ⟨(compactSize (script.size - parts.countP Option.isNone)).toArray⟩ ++ concat (parts.filterMap id)

private theorem littleEndian_eq (bytes : ByteArray) : LegacyScript.littleEndian bytes =
    decodeLE bytes.data.toList := by
  unfold LegacyScript.littleEndian
  induction bytes.data.toList with
  | nil => rfl
  | cons x xs ih => simp [decodeLE, ih]

private theorem cursor (bytes : ByteArray) (pos : Nat) (inside : pos < bytes.size) :
    (LegacyScript.scriptOpEnd bytes pos, bytes[pos]! == 0xab) =
      match readSpan bytes pos with
      | .separator => ((true, pos + 1), true)
      | .copy n => ((true, pos + 1 + n), false)
      | .truncated n => ((false, pos + 1 + n), false) := by
  let op := bytes[pos]!.toNat
  have sep : (bytes[pos]! == 0xab) = decide (op = 171) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact UInt8.toNat_inj.symm
  rw [sep]
  simp only [LegacyScript.scriptOpEnd, readSpan, Nat.not_le.mpr inside, ↓reduceIte,
    littleEndian_eq, Id.run, pure, Pure.pure, beq_iff_eq]
  rw [show bytes[pos]!.toNat = op from rfl]
  by_cases s : op = 171
  · simp [s]
  simp only [s, ↓reduceIte, decide_false]
  by_cases high : op > 78
  · simp [high]
  simp only [high, ↓reduceIte]
  generalize (if op < 76 then 0 else if op = 76 then 1 else if op = 77 then 2 else 4) = w
  by_cases short : bytes.size < pos + 1 + w
  · have : w > bytes.size - (pos + 1) := by omega
    simp [short, this]
  have fits : ¬w > bytes.size - (pos + 1) := by omega
  simp only [short, fits, ↓reduceIte]
  generalize (if w = 0 then op else decodeLE (bytes.extract (pos + 1) (pos + 1 + w)).data.toList) = n
  by_cases payload : bytes.size < pos + 1 + w + n
  · have : n > bytes.size - (pos + 1 + w) := by omega
    simp [payload, this]
  · have : ¬n > bytes.size - (pos + 1 + w) := by omega
    rw [if_neg this, if_neg payload]
    simp [Nat.add_assoc]

private theorem strip_eq (script : ByteArray) (fuel pos removed : Nat) (out : ByteArray)
    (enough : script.size - pos < fuel) :
    LegacyScript.stripCodeSeparators fuel script pos removed out =
      (removed + (spans script pos).countP Option.isNone,
        out ++ concat ((spans script pos).filterMap id)) := by
  induction fuel generalizing pos removed out with
  | zero => omega
  | succ fuel ih =>
    rw [LegacyScript.stripCodeSeparators, spans]
    by_cases inside : pos < script.size
    · simp only [inside, Nat.not_le.mpr inside, ↓reduceIte]
      have step := cursor script pos inside
      cases read : readSpan script pos with
      | separator =>
        simp only [read, Prod.mk.injEq] at step
        simp [step, ih (pos + 1) (removed + 1) out (by omega), Nat.add_assoc, Nat.add_comm]
      | copy n =>
        simp only [read, Prod.mk.injEq] at step
        simp [step, ih (pos + 1 + n) removed _ (by omega), concat, ByteArray.append_assoc]
      | truncated n => simp [read, Prod.mk.injEq] at step; simp [step, concat]
    · simp [inside, Nat.le_of_not_gt inside, concat]

theorem serializeLegacyScriptCode_eq (script : ByteArray) :
    serializeLegacyScriptCode script = scriptField script := by
  simp [serializeLegacyScriptCode, scriptField, strip_eq script (script.size + 1) 0 0 _ (by omega)]

private def vector (fields : List ByteArray) : ByteArray :=
  ⟨(compactSize fields.length).toArray⟩ ++ concat fields

/-- The transaction signature serializer selects its input vector, blanks
other scripts, and emits null outputs before the selected SINGLE output. -/
def signingData (tx : Transaction) (index : Nat) (script : ByteArray) (hashType : UInt32) :
    Except LegacySighashError LegacySigningData := do
  if index ≥ tx.inputs.size then throw .inputIndex
  if tx.inputs.any (fun i => i.previousOutput.txid.size != 32) then throw .outpointHashSize
  let single := (hashType &&& 31) == 3
  let noneMode := (hashType &&& 31) == 2
  if single && index ≥ tx.outputs.size then return .hashOne
  let inputs := if hashType &&& 128 == 0 then List.range tx.inputs.size else [index]
  let inputFields := inputs.map fun j =>
    let i := tx.inputs[j]!
    let code := if j == index then scriptField script else serializeByteVector ByteArray.empty
    let sequence := if j != index && (noneMode || single) then 0 else i.sequence.toNat
    concat [serializeOutPoint i.previousOutput, code, uintLE 4 sequence]
  let count := if noneMode then 0 else if single then index + 1 else tx.outputs.size
  let outputFields := (List.range count).map fun j =>
    if single && j != index then serializeTxOutput ⟨0xffffffffffffffff, ByteArray.empty⟩
    else serializeTxOutput tx.outputs[j]!
  return .preimage (concat [uintLE 4 tx.version.toNat, vector inputFields, vector outputFields,
    uintLE 4 tx.locktime.toNat, uintLE 4 hashType.toNat])

private theorem sizePrefix (width value len : Nat) :
    ByteArray.mk ((unsignedLE width value ++ compactSize len).toArray) =
      uintLE width value ++ ByteArray.mk (compactSize len).toArray := by
  ext1
  simp [uintLE]

/-- BASE signing agrees with the field specification for all 32-bit hash
types, including uint256::ONE and malformed transaction inputs. -/
theorem legacySigningData_eq (tx : Transaction) (index : Nat) (script : ByteArray)
    (hashType : UInt32) :
    legacySigningData tx index script hashType = signingData tx index script hashType := by
  have mode (n : UInt32) : ((hashType &&& 31) == n) = (hashType.toNat % 32 == n.toNat) := by
    have mask : (hashType &&& 31).toNat = hashType.toNat % 32 := by
      rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 5
    rw [← mask, Bool.eq_iff_iff]
    simp only [beq_iff_eq, UInt32.toNat_inj]
  unfold legacySigningData signingData validateLegacyTransaction
  split
  · simp [*, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  split
  · simp [*, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  simp only [*, bind, Except.bind, pure, Except.pure,
    show (2 : UInt32).toNat = 2 by rfl, show (3 : UInt32).toNat = 3 by rfl]
  split
  · rfl
  simp only [serializeLegacyScriptCode_eq, sizePrefix, uintLE_append, vector, List.length_map,
    List.length_range, concat, List.foldr_cons, List.foldr_nil, ByteArray.append_empty,
    ByteArray.append_assoc, apply_ite serializeTxOutput]
  by_cases anyone : hashType &&& 128 = 0 <;>
    simp [anyone, ByteArray.append_assoc, foldListFields, concat, uintLE, serializeByteVector] <;> rfl

theorem legacySignatureHash_eq (tx : Transaction) (index : Nat) (script : ByteArray)
    (hashType : UInt32) :
    legacySignatureHash tx index script hashType = (signingData tx index script hashType).map
      (fun | .hashOne => ⟨#[1] ++ Array.replicate 31 0⟩ | .preimage bytes => doubleSHA256 bytes) := by
  rw [legacySignatureHash, legacySigningData_eq]
  cases signingData tx index script hashType with
  | error => rfl
  | ok data => cases data <;> rfl

end LeanMiniscript.Bitcoin.LegacySigning
