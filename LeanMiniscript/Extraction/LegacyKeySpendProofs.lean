import LeanMiniscript.Extraction.LegacySpendProofs
import LeanMiniscript.Extraction.EcdsaTransactionProofs
import LeanMiniscript.Extraction.LegacySignatureDeletionProofs
import LeanMiniscript.Miniscript.SatisfactionLemmas

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Psbt

private theorem sec_width {k : PubKey} {t} (c : Compiled t (.c (.pk_k k))) :
    k.bytes.size = 33 ∨ k.bytes.size = 65 := by
  have h := c.allowed
  change KeyEncoding.validatePublicKey k.bytes = true at h
  unfold KeyEncoding.validatePublicKey at h
  split at h
  · rename_i test; exact Or.inl (beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1)
  · split at h
    · rename_i test; exact Or.inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1)
    · contradiction

private theorem pk_layout {k : PubKey} {t} (c : Compiled t (.c (.pk_k k))) :
    c.bytes = Psbt.pushData k.bytes ++ ByteArray.mk #[0xac] := by
  have ser := c.serialized
  have small : k.bytes.size < 65536 := by rcases sec_width c with h | h <;> omega
  rcases sec_width c with width | width <;>
    simp [compileConcrete, compileWithKeyHash, serializeScript, serializeElement, serializePushData,
      width, LegacyScriptSig.push_eq _ small, bind, Except.bind, pure, Except.pure] at ser <;>
    exact ser.symm

theorem pk_output_shape {k : PubKey} {t} (c : Compiled t (.c (.pk_k k))) :
    decodeCoreWitnessProgram? c.bytes = none ∧ coreScriptIsP2SH c.bytes = false := by
  let pre := ByteArray.mk #[UInt8.ofNat k.bytes.size]
  let tail := ByteArray.mk #[0xac]
  have small : k.bytes.size < 76 := by rcases sec_width c with h | h <;> omega
  rw [pk_layout c]
  simp only [Psbt.pushData, ScriptBytes.pushData, small, ↓reduceIte]
  change decodeCoreWitnessProgram? (pre ++ k.bytes ++ tail) = none ∧
    coreScriptIsP2SH (pre ++ k.bytes ++ tail) = false
  have first : (pre ++ k.bytes ++ tail)[0]! = UInt8.ofNat k.bytes.size := by
    have l : pre.size = 1 := rfl
    rw [getElem!_pos _ _ (by simp [l]; omega), ByteArray.getElem_append_left (by simp [l]; omega),
      ByteArray.getElem_append_left (by omega)]
    rfl
  rcases sec_width c with width | width <;>
    simp only [decodeCoreWitnessProgram?, coreScriptIsP2SH, first, ByteArray.size_append, width] <;>
    exact ⟨rfl, rfl⟩

private theorem short_push (b : ByteArray) (bound : b.size ≤ 73) (unit : b.size ≠ 1) :
    (Psbt.pushData b).size = 1 + b.size ∧
    coreLegacyMinimalPush (LegacyScriptSig.pushOpcode b.size).toNat b = true := by
  have short : b.size < 76 := by omega
  have byte : b.size % 256 = b.size := Nat.mod_eq_of_lt (by omega)
  by_cases empty : b.size = 0 <;>
    simp [Psbt.pushData, ScriptBytes.pushData, LegacyScriptSig.pushOpcode, coreLegacyMinimalPush,
      short, empty, unit, UInt8.toNat_ofNat, byte, show b.size ≤ 75 by omega]

/-- A PK dissatisfaction uses the empty signature. A BIP66 signature with
its hash type has between 9 and 73 bytes. In both cases all scriptSig
framing checks pass under any flags, including MINIMALDATA. -/
theorem pk_signature_framing {k : PubKey} {t} (c : Compiled t (.c (.pk_k k)))
    (f : CoreVerificationFlags) (sig : ByteArray) (hi : sig.size ≤ 73) (unit : sig.size ≠ 1) :
    Framing f (t.arguments c.bytes [sig]) ∧
    (serializeArguments (t.arguments c.bytes [sig])).size ≤ 142 := by
  have redeem : c.bytes.size = 35 ∨ c.bytes.size = 67 := by
    rw [pk_layout c]
    rcases sec_width c with w | w <;> simp [Psbt.pushData, ScriptBytes.pushData, w] <;> decide
  have lo : c.bytes.size ≤ 73 := by omega
  obtain ⟨len, minimal⟩ := short_push sig hi unit
  obtain ⟨redeemLen, redeemMinimal⟩ := short_push c.bytes lo (by omega)
  have size : (serializeArguments (t.arguments c.bytes [sig])).size ≤ 142 := by
    cases t <;>
      simp [Target.arguments, serializeArguments, len, redeemLen] <;> omega
  refine ⟨⟨by omega, by cases t <;> simp [Target.arguments], ?_⟩, size⟩
  cases t <;> simp [Target.arguments] <;> grind

/-- CHECKSIG on the original signed script after BASE FindAndDelete. -/
def pkCheck (f : ScriptFlags) (ctx : TxContext) (oracles : SignatureVersion → ByteArray → CryptoOracle)
    (b sig key : ByteArray) : Except ScriptError Bool :=
  let (code, removed) := coreFindAndDelete b (coreSignaturePush sig)
  if removed > 0 && f.constScriptCode then .error .sigFindAndDelete
  else
    let oracle := oracles .base code
    checkSigWithEncoding oracle.checkSig oracle.checkSchnorrSig f
      {ctx with sigVersion := .base, taproot := none} sig key

/-- The initial key push can overflow even when the scriptSig fits. BASE
returns the first script-code or signature error before inspecting truth. -/
theorem execute_pk {k : PubKey} {t} (c : Compiled t (.c (.pk_k k)))
    (f : CoreVerificationFlags) (ctx : TxContext) (oracles : SignatureVersion → ByteArray → CryptoOracle)
    (s : Stack) :
    executeCoreScript f ctx oracles {scriptBytes := c.bytes, stack := s} =
      if s.length + 1 > 1000 then .error (.script .stackSize)
      else match s with
        | [] => .error (.script .stackUnderflow)
        | sig :: extra => match pkCheck f.script ctx oracles c.bytes sig k.bytes with
          | .error e => .error (.script e)
          | .ok value => .ok (boolToElement value :: extra) := by
  have size : c.bytes.size ≤ 10000 := by
    cases t with
    | bare => exact c.sizeBound
    | p2sh => exact Nat.le_trans c.sizeBound (by decide : 520 ≤ 10000)
  have short : ∀ x ∈ compileConcrete (.c (.pk_k k)), x.pushSize < 76 := by
    rcases sec_width c with width | width <;>
      simp [compileConcrete, compileWithKeyHash, ScriptElement.pushSize, width]
  rw [execute_base_serialized _ _ _ _ _ size short c.serialized]
  have small : k.bytes.size ≤ 520 := by rcases sec_width c with h | h <;> omega
  cases s with
  | nil =>
    simp +decide [compileConcrete, compileWithKeyHash, evaluateScriptCodeRuntime, runtimeStep,
      ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, chargeOperations,
      chargedOperationCount, opcodeKeyCount, runtimeInstruction, executeRuntimeElement, prepareValidationWeight,
      ScriptElement.underTimelockFlags, ScriptElement.pushSize, checkRuntimeStack, maxScriptElementSize,
      maxStackSize, maxOpsPerScript, evaluate, Nat.not_lt.mpr small, Except.map, bind, Except.bind, pure, Except.pure]
  | cons sig extra =>
    by_cases full : 1000 < extra.length + 1 + 1
    · simp +decide [compileConcrete, compileWithKeyHash, evaluateScriptCodeRuntime, runtimeStep,
        ScriptCodeOracles.forStep, removeSignatures, chargeOperations,
        runtimeInstruction, executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
        ScriptElement.pushSize, checkRuntimeStack, maxScriptElementSize, maxStackSize, evaluate, full,
        Nat.not_lt.mpr small, bind, Except.bind, pure, Except.pure]
    · have room : ¬1000 < extra.length + 1 := by omega
      cases deleted : coreFindAndDelete c.bytes (coreSignaturePush sig) with
      | mk code count =>
        by_cases const : (decide (count > 0) && f.script.constScriptCode) = true
        all_goals
          cases ck : checkSigWithEncoding (oracles .base code).checkSig (oracles .base code).checkSchnorrSig
            f.script {ctx with sigVersion := .base, taproot := none} sig k.bytes <;>
            simp +decide [compileConcrete, compileWithKeyHash, evaluateScriptCodeRuntime, runtimeStep,
              ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, chargeOperations,
              chargedOperationCount, opcodeKeyCount, runtimeInstruction, executeRuntimeElement,
              prepareValidationWeight, ScriptElement.underTimelockFlags, ScriptElement.pushSize, checkRuntimeStack,
              maxScriptElementSize, maxOpsPerScript, maxStackSize, evaluate, room, full, Nat.not_lt.mpr small,
              pkCheck, deleted, ck, const, Except.map, bind, Except.bind, pure, Except.pure, throw,
              throwThe, MonadExceptOf.throw]

theorem pk_transaction_iff (tx : Transaction) (i : Nat) (amount : UInt64) (f : ScriptFlags)
    (ctx : TxContext) (bytes sig key : ByteArray) :
    pkCheck f ctx (transactionSignatureOracle tx i amount) bytes sig key = .ok true ↔
      (f.constScriptCode = true → (coreFindAndDelete bytes (coreSignaturePush sig)).2 = 0) ∧
      checkSigEncodingFor f .base sig key = .ok () ∧
      EcdsaTransaction.Accepts tx i amount .base (coreFindAndDelete bytes (coreSignaturePush sig)).1 sig key := by
  cases del : coreFindAndDelete bytes (coreSignaturePush sig) with
  | mk code count =>
    simp only [pkCheck, del, Bool.and_eq_true, decide_eq_true_eq]
    by_cases guard : count > 0 ∧ f.constScriptCode = true
    · rcases guard with ⟨pos, on⟩
      simp [on, pos, Nat.ne_of_gt pos]
    · have allowed : f.constScriptCode = true → count = 0 := fun on =>
        Nat.eq_zero_of_not_pos fun pos => guard ⟨pos, on⟩
      rw [if_neg guard]
      simp only [checkSigWithEncoding, checkedVerifySigFor]
      cases enc : checkSigEncodingFor f .base sig key with
      | error e => simp
      | ok v =>
        cases v
        rw [← EcdsaTransaction.check_iff tx i amount .base code sig key ctx.sigHash]
        cases valid : (transactionSignatureOracle tx i amount .base code).checkSig sig key ctx.sigHash <;>
          by_cases null : nullFailSatisfied f [sig] <;> simp [null] <;> exact allowed

end LeanMiniscript.Miniscript.Legacy
