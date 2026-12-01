import LeanMiniscript.Miniscript.LegacyContextProofs
import LeanMiniscript.Miniscript.CompileConcreteProofs
import LeanMiniscript.Psbt.LegacyScriptSigProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction
open LeanMiniscript.Psbt CoreScriptExecution

private theorem typedReading {bytes offset script} (h : CoreTapscriptEncoding bytes offset script) :
    CoreTypedReading bytes offset script := by
  induction script generalizing offset with
  | nil => exact h
  | cons el tail ih =>
    simp only [CoreTapscriptEncoding] at h
    simp only [CoreTypedReading]
    cases read : readCoreRawInstruction bytes offset with
    | error => simp [read] at h
    | ok i =>
      simp only [read] at h
      refine ⟨h.1, h.2.1, ?_, ih h.2.2.2⟩
      have enc := h.2.2.1
      cases el <;> first | exact enc | contradiction

/-- Execute the source instructions of a serialized BASE script with the
original bytes as scriptCode at signature opcodes. -/
theorem execute_base_serialized (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) {bytes : ByteArray} (script : Script)
    (s : Stack) (size : bytes.size ≤ 10000)
    (short : ∀ x ∈ script, x.pushSize < 76) (ser : serializeScript script = .ok bytes) :
    executeCoreScript f ctx oracles { scriptBytes := bytes, stack := s } =
      evaluateScriptCodeRuntime (oracles .base) bytes 0 0 script
        { stack := s, altStack := [], weight := 0 } f.script {ctx with sigVersion := .base, taproot := none} := by
  have enc := typedReading (CoreTapscriptEncoding.of_serializeScript script bytes short ser)
  have bound := enc.length_bound
  rw [executeCoreScript, if_neg (by simp [Nat.not_lt.mpr size])]
  exact executeCoreRawLoop_typed _ _ _ _ _ _ _ (by simp at bound ⊢; omega) enc

private def commitmentScript (digest : ByteArray) : Script :=
  [.op .OP_HASH160, .pushData digest, .op .OP_EQUAL]

private theorem digest_size (b : ByteArray) : (LeanHash160.hash160 b).size = 20 :=
  concreteKeyHash_size ⟨b⟩

private theorem commitment_bytes (b : ByteArray) :
    serializeScript (commitmentScript (LeanHash160.hash160 b)) = .ok (ScriptBytes.p2sh b) := by
  simp [commitmentScript, serializeScript, serializeElement, serializePushData,
    serializeLengthPrefixedPush, pushDataPrefix, digest_size, bind, Except.bind,
    pure, Except.pure, ScriptBytes.p2sh, ByteArray.append_assoc]
  rfl

private theorem p2sh_size (b : ByteArray) : (ScriptBytes.p2sh b).size = 23 := by
  simp [ScriptBytes.p2sh, digest_size]
  rfl

/-- The outer script consumes the redeem script, checks its concrete HASH160
commitment and leaves the argument stack intact. The digest push needs one
temporary slot in addition to the redeem item. -/
theorem execute_p2sh_commitment (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (b : ByteArray) (s : Stack)
    (hash : (oracles .base (ScriptBytes.p2sh b)).hash160 b = LeanHash160.hash160 b)
    (depth : s.length + 2 ≤ 1000) :
    executeCoreScript f ctx oracles { scriptBytes := ScriptBytes.p2sh b, stack := b :: s } =
      .ok (trueElement :: s) := by
  have short : ∀ x ∈ commitmentScript (LeanHash160.hash160 b), x.pushSize < 76 := by
    simp [commitmentScript, ScriptElement.pushSize, digest_size]
  rw [execute_base_serialized _ _ _ _ _ (by rw [p2sh_size]; decide) short (commitment_bytes b)]
  have first : ¬1000 < s.length + 1 := by omega
  have second : ¬1000 < s.length + 1 + 1 := by omega
  simp +decide [commitmentScript, evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep,
    instructionSignatures, removeSignatures, chargeOperations, chargedOperationCount, opcodeKeyCount,
    runtimeInstruction, executeRuntimeElement, prepareValidationWeight, ScriptElement.underTimelockFlags,
    ScriptElement.pushSize, checkRuntimeStack, maxScriptElementSize, maxOpsPerScript, maxStackSize,
    evaluate, digest_size, first, second, hash, Except.map, bind, Except.bind, pure, Except.pure]

private theorem commitment_shape (b : ByteArray) :
    coreScriptIsP2SH (ScriptBytes.p2sh b) = true ∧
    decodeCoreWitnessProgram? (ScriptBytes.p2sh b) = none := by
  let d := LeanHash160.hash160 b
  let pre := ByteArray.mk #[0xa9, 0x14]
  let post := ByteArray.mk #[0x87]
  have n : d.size = 20 := digest_size b
  have len : pre.size = 2 := rfl
  have m : (pre ++ d).size = 22 := by simp [len, n]
  have fst : (ScriptBytes.p2sh b)[0]! = 0xa9 := by
    change (pre ++ d ++ post)[0]! = _
    rw [getElem!_pos _ _ (by simp [m, post]),
      ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_left (by omega)]
    rfl
  have snd : (ScriptBytes.p2sh b)[1]! = 0x14 := by
    change (pre ++ d ++ post)[1]! = _
    rw [getElem!_pos _ _ (by simp [m, post]),
      ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_left (by omega)]
    rfl
  have last : (ScriptBytes.p2sh b)[22]! = 0x87 := by
    change (pre ++ d ++ post)[22]! = _
    rw [getElem!_pos _ _ (by simp [m, post]), ByteArray.getElem_append_right (by omega)]
    simp [m, post]; rfl
  simp only [coreScriptIsP2SH, decodeCoreWitnessProgram?, p2sh_size, fst, snd, last]
  exact ⟨rfl, rfl⟩

def Target.arguments : Target → ByteArray → Witness → Witness
  | .bare, _, args => args
  | .p2sh, b, args => args ++ [b]

/-- Consensus sizes for the pushed scriptSig items, plus their minimal
vector encodings when MINIMALDATA is enabled. -/
structure Framing (f : CoreVerificationFlags) (xs : Witness) : Prop where
  size : (serializeArguments xs).size ≤ 10000
  depth : xs.length ≤ 1000
  items : ∀ b ∈ xs, b.size ≤ 520 ∧
    (f.script.minimalData = true → coreLegacyMinimalPush (LegacyScriptSig.pushOpcode b.size).toNat b = true)

theorem Framing.execute_arguments {f xs} (h : Framing f xs) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) :
    coreScriptIsPushOnly (serializeArguments xs) = true ∧
    executeCoreScript f ctx oracles { scriptBytes := serializeArguments xs } = .ok xs.reverse := by
  have width (b) (mem : b ∈ xs) : b.size < 65536 := by have := (h.items b mem).1; omega
  refine ⟨LegacyScriptSig.pushOnly _ width, ?_⟩
  simp [LegacyScriptSig.execute_scriptSig f ctx oracles _ width, Nat.not_lt.mpr h.size,
    LegacyScriptSig.pushStack_ok _ _ [] (by simpa using h.depth) h.items]

def stackVerdict (f : CoreVerificationFlags) (s : Stack) : Except CoreVerificationError Unit := do
  requireTruthy s
  if f.cleanStack && s.length != 1 then throw (.script .cleanStack)

/-- Core consensus execution for a canonical scriptSig. Bare evaluation and
P2SH redemption both give the fragment its generated arguments in stack
order. The result includes all BASE script errors and the final truth and
CLEANSTACK checks. -/
theorem canonical_base_verdict (t : Target) (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (key : CoreKeyPathChecker)
    (b : ByteArray) (args : Witness) (frame : Framing f (t.arguments b args))
    (ordinary : decodeCoreWitnessProgram? b = none)
    (bare : t = .bare → coreScriptIsP2SH b = false)
    (sh : t = .p2sh → f.p2sh = true ∧ args.length + 2 ≤ 1000 ∧
      (oracles .base (ScriptBytes.p2sh b)).hash160 b = LeanHash160.hash160 b) :
    coreVerifyScript f ctx oracles key (serializeArguments (t.arguments b args)) (t.output b) [] =
      (executeCoreScript f ctx oracles { scriptBytes := b, stack := args.reverse }).bind (stackVerdict f) := by
  obtain ⟨push, sig⟩ := Framing.execute_arguments frame ctx oracles
  cases t with
  | bare =>
    simp only [Target.arguments, Target.output] at *
    cases h : executeCoreScript f ctx oracles { scriptBytes := b, stack := args.reverse } with
    | error => simp [coreVerifyScript, verifyScriptWith, verifyCoreScripts, push, sig, h, bind, Except.bind]
    | ok stack =>
      cases tr : requireTruthy stack <;> cases f.witness <;> cases f.cleanStack <;>
        simp [coreVerifyScript, verifyScriptWith, verifyCoreScripts, push, sig, h, tr, ordinary,
          bare trivial, stackVerdict, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  | p2sh =>
    simp only [Target.arguments, Target.output, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append] at *
    obtain ⟨enabled, depth, hash⟩ := sh trivial
    obtain ⟨p2sh, noProgram⟩ := commitment_shape b
    have outer := execute_p2sh_commitment f ctx oracles b args.reverse hash (by simpa using depth)
    have ok : requireTruthy (trueElement :: args.reverse) = .ok () := rfl
    cases inner : executeCoreScript f ctx oracles { scriptBytes := b, stack := args.reverse } with
    | error =>
      cases f.witness <;> cases f.cleanStack <;>
        simp [coreVerifyScript, verifyScriptWith, verifyCoreScripts, sig, push, outer, ok, p2sh,
          noProgram, enabled, inner, bind, Except.bind]
    | ok stack =>
      cases tr : requireTruthy stack <;> cases f.witness <;> cases f.cleanStack <;>
        simp [coreVerifyScript, verifyScriptWith, verifyCoreScripts, sig, push, outer, ok, p2sh,
          noProgram, enabled, inner, ordinary, tr, stackVerdict, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end LeanMiniscript.Miniscript.Legacy
