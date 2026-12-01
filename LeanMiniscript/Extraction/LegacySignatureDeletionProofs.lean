import LeanMiniscript.Extraction.TypedScriptReader
import LeanMiniscript.Extraction.TransactionSignatures
import LeanMiniscript.Bitcoin.LegacySigningProofs

namespace LeanMiniscript.Extraction.LegacyDeletion

open LeanMiniscript.Script LeanMiniscript.Bitcoin

/-- On a match, skip a complete copy of the needle and count it. On a
nonmatch, copy one decoded instruction and advance past its payload. A
failed GetOp preserves the entire remaining suffix. -/
private def scan (bytes needle : ByteArray) (pos : Nat) : ByteArray × Nat :=
  if pos < bytes.size then
    if _hit : 0 < needle.size ∧ pos + needle.size ≤ bytes.size ∧
        (bytes.extract pos (pos + needle.size) == needle) = true then
      let (tail, n) := scan bytes needle (pos + needle.size)
      (tail, n + 1)
    else match _h : readCoreRawInstruction bytes pos with
      | .error _ => (bytes.extract pos bytes.size, 0)
      | .ok op =>
        let (tail, n) := scan bytes needle op.nextOffset
        (bytes.extract pos op.nextOffset ++ tail, n)
  else (ByteArray.empty, 0)
termination_by bytes.size - pos
decreasing_by
  · have := _hit.1; omega
  · have := (readCoreRawInstruction_bounds _h).2.1; omega

def delete (bytes needle : ByteArray) : ByteArray × Nat :=
  if needle.size = 0 then (bytes, 0) else scan bytes needle 0

private theorem loop_eq (bytes needle : ByteArray) (nz : 0 < needle.size)
    (fuel pos : Nat) (prefixBytes : ByteArray) (count : Nat) (enough : bytes.size - pos < fuel) :
    findAndDeleteLoop bytes needle fuel pos prefixBytes count =
      (prefixBytes ++ (scan bytes needle pos).1, count + (scan bytes needle pos).2) := by
  induction fuel generalizing pos prefixBytes count with
  | zero => omega
  | succ fuel ih =>
    rw [findAndDeleteLoop, scan]
    by_cases inside : pos < bytes.size
    · have before := Nat.not_le.mpr inside
      simp only [inside, before, ↓reduceIte, nz, true_and, Bool.and_eq_true, decide_eq_true_eq]
      split
      · simp [ih (pos + needle.size) prefixBytes (count + 1) (by omega), Nat.add_assoc, Nat.add_comm]
      · cases h : readCoreRawInstruction bytes pos with
        | error => simp
        | ok op =>
          have := (readCoreRawInstruction_bounds h).2.1
          simp [ih op.nextOffset (prefixBytes ++ bytes.extract pos op.nextOffset) count (by omega),
            ByteArray.append_assoc]
    · simp [inside, Nat.le_of_not_gt inside]

theorem coreFindAndDelete_eq (bytes needle : ByteArray) :
    coreFindAndDelete bytes needle = delete bytes needle := by
  by_cases empty : needle.size = 0
  · simp [coreFindAndDelete, delete, empty]
  · simp [coreFindAndDelete, delete, empty, loop_eq bytes needle (by omega) (bytes.size + 1) 0 _ 0 (by omega)]

private theorem scan_unchanged (b needle : ByteArray) (pos : Nat) :
    (scan b needle pos).2 = 0 → (scan b needle pos).1 = b.extract pos b.size := by
  rw [scan]
  split
  · split
    · simp
    · split
      · simp
      · rename_i op read
        intro zero
        have bounds := readCoreRawInstruction_bounds read
        exact (congrArg (b.extract pos op.nextOffset ++ ·) (scan_unchanged b needle op.nextOffset zero)).trans
          (b.extract_eq_extract_append_extract op.nextOffset (by omega) (by omega)).symm
  · rename_i eof
    simp [ByteArray.extract_eq_empty_iff.mpr (by omega : min b.size b.size ≤ pos)]
termination_by b.size - pos
decreasing_by omega

/-- Under CONST_SCRIPTCODE a successful check reports zero removals. In
that case the transaction checker sees the exact original script bytes. -/
theorem unchanged_of_zero (b needle : ByteArray) (zero : (coreFindAndDelete b needle).2 = 0) :
    (coreFindAndDelete b needle).1 = b := by
  rw [coreFindAndDelete_eq] at zero ⊢
  unfold delete at zero ⊢
  split <;> rename_i h
  · rfl
  · simp only [h, ↓reduceIte] at zero
    simpa using scan_unchanged b needle 0 zero

/-- CHECKMULTISIG removes each signature's serialized push from the result
of the preceding deletion. The list may contain repeated signatures. -/
def deletePushes (bytes : ByteArray) : Stack → ByteArray × Nat
  | [] => (bytes, 0)
  | sig :: rest =>
    let (code, n) := delete bytes (coreSignaturePush sig)
    let (result, m) := deletePushes code rest
    (result, n + m)

theorem removeSignatures_eq (bytes : ByteArray) (signatures : Stack) :
    removeSignatures bytes signatures = deletePushes bytes signatures := by
  suffices acc : ∀ (code : ByteArray) (n : Nat),
      signatures.foldl (fun (p : ByteArray × Nat) sig =>
        let (next, removed) := coreFindAndDelete p.1 (coreSignaturePush sig)
        (next, p.2 + removed)) (code, n) =
      ((deletePushes code signatures).1, n + (deletePushes code signatures).2) by
    simpa [removeSignatures] using acc bytes 0
  induction signatures with
  | nil => intro code n; simp [deletePushes]
  | cons sig rest ih =>
    intro code n
    simp only [coreFindAndDelete_eq] at ih
    simp only [List.foldl_cons, deletePushes, coreFindAndDelete_eq, ih, Nat.add_assoc]

/-- Zero total removals preserve the original scriptCode across all signatures. -/
theorem removeSignatures_unchanged {sigs : Stack} {b : ByteArray} (zero : (removeSignatures b sigs).2 = 0) :
    (removeSignatures b sigs).1 = b := by
  rw [LegacyDeletion.removeSignatures_eq] at zero ⊢
  induction sigs generalizing b with
  | nil => rfl
  | cons sig sigs ih =>
    simp only [LegacyDeletion.deletePushes] at zero ⊢
    obtain ⟨head, tail⟩ := Nat.add_eq_zero_iff.mp zero
    rw [ih tail, ← LegacyDeletion.coreFindAndDelete_eq]
    exact LegacyDeletion.unchanged_of_zero _ _ (by simpa only [LegacyDeletion.coreFindAndDelete_eq] using head)

/-- The signature below the top key for CHECKSIG, or the signature list
visited by CHECKMULTISIG. Malformed frames supply no deletion candidates. -/
inductive Operands (state : RuntimeState) (flags : ScriptFlags) : Opcode → Stack → Prop where
  | single (op) (which : op = .OP_CHECKSIG ∨ op = .OP_CHECKSIGVERIFY) :
    Operands state flags op ((state.stack.drop 1).take 1)
  | multi (op) (which : op = .OP_CHECKMULTISIG ∨ op = .OP_CHECKMULTISIGVERIFY) :
    Operands state flags op (match decodeCheckMultiSigOperands flags state.stack with
      | .ok frame => frame.signatures | .error _ => [])

private theorem operands_eq {state flags op sigs} (frame : Operands state flags op sigs) :
    instructionSignatures op state flags = sigs := by
  cases frame with
  | single which =>
    rcases which with rfl | rfl <;> simp only [instructionSignatures] <;> cases state.stack with
    | nil => rfl
    | cons key tail => cases tail <;> rfl
  | multi which => rcases which with rfl | rfl <;> rfl

/-- The ECDSA result against the independent BASE signing fields. -/
def signatureAccepts (tx : Transaction) (index : Nat) (code sig key : ByteArray) : Bool :=
  if sig.size = 0 then false else
    let hashType := UInt32.ofNat sig[sig.size - 1]!.toNat
    match LegacySigning.signingData tx index code hashType with
    | .error _ => false
    | .ok fields => ECDSA.verify (sig.extract 0 (sig.size - 1)) key fields.digest

def fieldOracle (tx : Transaction) (index : Nat) (code : ByteArray) : CryptoOracle :=
  CryptoOracle.pureLeanHashes (fun sig key _ => signatureAccepts tx index code sig key) Schnorr.verify

private theorem oracle_eq (tx : Transaction) (index : Nat) (amount : UInt64) (code : ByteArray) :
    transactionSignatureOracle tx index amount .base code = fieldOracle tx index code := by
  unfold transactionSignatureOracle fieldOracle
  congr 1
  funext sig key suppliedHash
  simp only [signatureAccepts, legacySignatureHash, LegacySigning.legacySigningData_eq,
    show (SignatureVersion.base == .witnessV0) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  by_cases empty : sig.size = 0
  · simp [empty]
  simp only [empty, ↓reduceIte]
  cases LegacySigning.signingData tx index code (UInt32.ofNat sig[sig.size - 1]!.toNat) <;> rfl

/-- At an active BASE signature opcode, remove every frame signature from
the suffix after the last executed separator before checking any candidate.
CONST_SCRIPTCODE rejects a deletion before ECDSA or transaction hashing. -/
theorem transactionCheck_afterDeletion (tx : Transaction) (index : Nat) (amount : UInt64)
    (script : ByteArray) (separatorEnd : Nat) (state : RuntimeState) (flags : ScriptFlags)
    (ctx : TxContext) (base : ctx.sigVersion = .base) (active : state.conditions.all id = true)
    (op : Opcode) (sigs : Stack) (frame : Operands state flags op sigs) :
    let suffix := script.extract separatorEnd script.size
    let oracles : ScriptCodeOracles := ⟨transactionSignatureOracle tx index amount .base, suffix⟩
    oracles.forStep (.op op) state flags ctx =
      let (code, removed) := deletePushes suffix sigs
      if removed > 0 && flags.constScriptCode then .error .sigFindAndDelete
      else .ok (fieldOracle tx index code) := by
  dsimp only
  simp only [ScriptCodeOracles.forStep, active, base, show (SignatureVersion.base == .base) = true from rfl,
    Bool.and_self, ↓reduceIte,
    operands_eq frame, removeSignatures_eq]
  by_cases denied : ((decide (0 < (deletePushes (script.extract separatorEnd script.size) sigs).2)) &&
      flags.constScriptCode) = true
  · rw [if_pos denied, if_pos denied]; rfl
  rw [if_neg denied, if_neg denied]
  rw [oracle_eq]
  rfl

/-- The complete runtime step charges keys and operations first, then
applies the deletion guard, then runs the original opcode with field-based
ECDSA checks. Stack and signature matching errors retain their order. -/
theorem runtimeStep_afterDeletion (tx : Transaction) (index : Nat) (amount : UInt64)
    (script : ByteArray) (separatorEnd : Nat) (state : RuntimeState) (flags : ScriptFlags)
    (ctx : TxContext) (base : ctx.sigVersion = .base) (active : state.conditions.all id = true)
    (op : Opcode) (sigs : Stack) (frame : Operands state flags op sigs) :
    let suffix := script.extract separatorEnd script.size
    runtimeStep ⟨transactionSignatureOracle tx index amount .base, suffix⟩ (.op op) state flags ctx = (do
      let charged ← chargeOperations (.op op) state flags ctx
      let (code, removed) := deletePushes suffix sigs
      if removed > 0 && flags.constScriptCode then throw .sigFindAndDelete
      runtimeInstruction (fieldOracle tx index code) (.op op) charged flags ctx) := by
  dsimp only
  unfold runtimeStep
  rw [transactionCheck_afterDeletion _ _ _ _ _ _ _ _ base active _ _ frame]
  cases chargeOperations (.op op) state flags ctx with
  | error => rfl
  | ok charged =>
    cases deletePushes (script.extract separatorEnd script.size) sigs with
    | mk code n =>
      dsimp only
      cases (decide (n > 0) && flags.constScriptCode) <;> rfl

end LeanMiniscript.Extraction.LegacyDeletion
