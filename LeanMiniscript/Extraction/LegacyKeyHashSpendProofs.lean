import LeanMiniscript.Extraction.LegacySpendObligations

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

private theorem digestSize (b : ByteArray) : (LeanHash160.hash160 b).size = 20 :=
  concreteKeyHash_size ⟨b⟩

private def keyHashScript (k : PubKey) : Script := [.op .OP_DUP, .op .OP_HASH160,
  .pushData (LeanHash160.hash160 k.bytes), .op .OP_EQUALVERIFY, .op .OP_CHECKSIG]

private theorem serializedPKH {k : PubKey} {t} (c : Compiled t (.c (.pk_h k))) :
    serializeScript (keyHashScript k) = .ok c.bytes := c.serialized

theorem pkh_layout {k : PubKey} {t} (c : Compiled t (.c (.pk_h k))) :
    c.bytes = ScriptBytes.p2pkh (LeanHash160.hash160 k.bytes) := by
  apply Except.ok.inj ((serializedPKH c).symm.trans ?_)
  simp [keyHashScript, serializeScript, serializeElement, serializePushData,
    serializeLengthPrefixedPush, pushDataPrefix, digestSize, bind, Except.bind,
    pure, Except.pure, ScriptBytes.p2pkh, ByteArray.append_assoc]
  rfl

private theorem byteSize {k : PubKey} {t} (c : Compiled t (.c (.pk_h k))) : c.bytes.size = 25 := by
  simp [pkh_layout c, ScriptBytes.p2pkh, digestSize]
  rfl

/-- A standard-sized signature, the SEC key, and an optional 25-byte redeem
script fit in 166 scriptSig bytes under the PSBT push serializer. -/
theorem pkh_signature_framing {k : PubKey} {t} (c : Compiled t (.c (.pk_h k)))
    (f : CoreVerificationFlags) (sig : ByteArray) (hi : sig.size ≤ 73) (unit : sig.size ≠ 1) :
    Framing f (t.arguments c.bytes [sig, k.bytes]) ∧
    (Psbt.serializeArguments (t.arguments c.bytes [sig, k.bytes])).size ≤ 166 := by
  have valid : KeyEncoding.validatePublicKey k.bytes = true := c.allowed
  have width : k.bytes.size = 33 ∨ k.bytes.size = 65 := by
    unfold KeyEncoding.validatePublicKey at valid
    split at valid
    · rename_i test; exact Or.inl (beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1)
    · split at valid
      · rename_i test; exact Or.inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1)
      · contradiction
  obtain ⟨ls, ms⟩ := short_push sig hi unit
  obtain ⟨lk, mk⟩ := short_push k.bytes (by omega) (by omega)
  have redeem := byteSize c
  obtain ⟨lr, mr⟩ := short_push c.bytes (by omega) (by omega)
  have size : (Psbt.serializeArguments (t.arguments c.bytes [sig, k.bytes])).size ≤ 166 := by
    cases t <;> simp [Target.arguments, Psbt.serializeArguments, ls, lk, lr] <;> omega
  refine ⟨⟨by omega, by cases t <;> simp [Target.arguments], ?_⟩, size⟩
  cases t <;> simp [Target.arguments] <;> grind

theorem pkh_output_shape {k : PubKey} {t} (c : Compiled t (.c (.pk_h k))) :
    decodeCoreWitnessProgram? c.bytes = none ∧ coreScriptIsP2SH c.bytes = false := by
  have first : c.bytes[0]! = 0x76 := by
    rw [pkh_layout c]
    rw [getElem!_pos _ _ (by simp [ScriptBytes.p2pkh, digestSize])]
    unfold ScriptBytes.p2pkh
    rw [ByteArray.getElem_append_left (by simp [digestSize]), ByteArray.getElem_append_left (by decide)]
    rfl
  simp only [decodeCoreWitnessProgram?, coreScriptIsP2SH, byteSize c, first]
  exact ⟨rfl, rfl⟩

private theorem checksigTail (s : Stack) (h : s.length ≤ 998) (f : CoreVerificationFlags)
    (ctx : TxContext) (o : SignatureVersion → ByteArray → CryptoOracle) (b : ByteArray) (key : ByteArray) :
    evaluateScriptCodeRuntime (o .base) b 4 0 [.op .OP_CHECKSIG]
      {stack := key :: s, altStack := [], weight := 0, operationCount := 3} f.script
      {ctx with sigVersion := .base, taproot := none} =
    match s with
    | [] => .error (.script .stackUnderflow)
    | sig :: extra => match pkCheck f.script ctx o b sig key with
      | .error e => .error (.script e)
      | .ok value => .ok (boolToElement value :: extra) := by
  cases s with
  | nil =>
    simp +decide [evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep, instructionSignatures,
      removeSignatures, chargeOperations, chargedOperationCount, opcodeKeyCount, runtimeInstruction,
      executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
      maxOpsPerScript, evaluate, bind, Except.bind, pure, Except.pure, Except.map, throw, throwThe, MonadExceptOf.throw]
  | cons sig extra =>
    have room : ¬1000 < extra.length + 1 := by simp at h; omega
    cases deleted : coreFindAndDelete b (coreSignaturePush sig) with
    | mk code count =>
      by_cases const : (decide (count > 0) && f.script.constScriptCode) = true
      all_goals
        cases ck : checkSigWithEncoding (o .base code).checkSig (o .base code).checkSchnorrSig
          f.script {ctx with sigVersion := .base, taproot := none} sig key <;>
          simp +decide [evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep, instructionSignatures,
            removeSignatures, chargeOperations, chargedOperationCount, opcodeKeyCount, runtimeInstruction,
            executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
            checkRuntimeStack, maxOpsPerScript, maxStackSize, evaluate, room,
            pkCheck, deleted, ck, const, Except.map, bind, Except.bind, pure, Except.pure, throw,
            throwThe, MonadExceptOf.throw]

/-- BASE checks the key commitment before it parses a signature. The DUP
and digest push need two temporary slots above the incoming stack. -/
theorem execute_pkh {k : PubKey} {t} (c : Compiled t (.c (.pk_h k)))
    (f : CoreVerificationFlags) (ctx : TxContext) (o : SignatureVersion → ByteArray → CryptoOracle)
    (s : Stack) :
    executeCoreScript f ctx o {scriptBytes := c.bytes, stack := s} =
      match s with
      | [] => .error (.script .stackUnderflow)
      | key :: rest =>
        if rest.length + 3 > 1000 then .error (.script .stackSize)
        else if LeanHash160.hash160 k.bytes ≠ (o .base c.bytes).hash160 key then .error (.script .equalVerify)
        else match rest with
          | [] => .error (.script .stackUnderflow)
          | sig :: extra => match pkCheck f.script ctx o c.bytes sig key with
            | .error e => .error (.script e)
            | .ok value => .ok (boolToElement value :: extra) := by
  have short : ∀ x ∈ keyHashScript k, x.pushSize < 76 := by
    simp [keyHashScript, ScriptElement.pushSize, digestSize]
  rw [execute_base_serialized _ _ _ _ _ (by rw [byteSize c]; decide) short (serializedPKH c)]
  cases s with
  | nil =>
    simp +decide [keyHashScript, evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep,
      instructionSignatures, removeSignatures, chargeOperations, chargedOperationCount, opcodeKeyCount,
      runtimeInstruction, executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
      evaluate, Except.map, bind, Except.bind,
      pure, Except.pure, Except.map, throw, throwThe, MonadExceptOf.throw]
  | cons key rest =>
    by_cases first : 1000 < rest.length + 1 + 1
    · have full : 1000 < rest.length + 3 := by omega
      simp +decide [keyHashScript, evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep,
        instructionSignatures, removeSignatures, chargeOperations, chargedOperationCount, opcodeKeyCount,
        runtimeInstruction, executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
        maxOpsPerScript, maxStackSize, evaluate, checkRuntimeStack,
        first, full, Except.map, bind, Except.bind, pure, Except.pure, Except.map]
    · have room : rest.length ≤ 998 := by omega
      have finalDepth : ¬1000 < rest.length + 1 := by omega
      have tail := checksigTail rest room f ctx o c.bytes key
      by_cases full : 1000 < rest.length + 3 <;>
        by_cases same : (o .base c.bytes).hash160 key = LeanHash160.hash160 k.bytes <;>
        simp +decide [keyHashScript, evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep,
          instructionSignatures, removeSignatures, chargeOperations, chargedOperationCount, opcodeKeyCount,
          runtimeInstruction, executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
          ScriptElement.pushSize, maxScriptElementSize, maxOpsPerScript, maxStackSize, evaluate, checkRuntimeStack,
          digestSize, finalDepth, first, full, same, Ne.symm, Except.map, bind, Except.bind, pure, Except.pure, throw,
          throwThe, MonadExceptOf.throw] at tail ⊢
      cases rest <;> exact tail

end LeanMiniscript.Miniscript.Legacy
