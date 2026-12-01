import LeanMiniscript.Extraction.TransactionOracleTrace
import LeanMiniscript.Extraction.WitnessMaterialProofs

namespace LeanMiniscript.Extraction.TransactionOracleTrace

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Miniscript

private abbrev modelFamily : SignatureVersion → ByteArray → CryptoOracle := fun _ _ => CryptoOracle.model

/-- Interpretation on the witness script's reached calls. The initial stack
uses wire order reversed, and Tapscript debits the serialized witness budget. -/
def OnWitness (sc : ScriptContext) (tx : Transaction) (i : Nat) (amount : UInt64)
    (script : Script) (ctx : TxContext) (f : CoreVerificationFlags) (bytes : ByteArray)
    (args suffix : Witness) : Prop :=
  let context := compiledScriptContext sc ctx bytes
  let weight := match sc with | .p2wsh => 0 | .tapscript => initialValidationWeight (args ++ suffix)
  ModelsCalls tx i amount context.sigVersion bytes script
    { stack := args.reverse, altStack := [], weight := weight } f.script context

private theorem witness_congr {a b : CoreScriptExecutor} (f : CoreVerificationFlags)
    (r : CoreScriptExecutionRequest) (h : a r = b r) :
    executeCoreWitnessScript a f r = executeCoreWitnessScript b f r := by
  unfold executeCoreWitnessScript
  rw [h]

/-- Exact native compiled-spend verdict for any candidate witness. Only
calls on this witness require interpretation against the abstract symbols. -/
theorem compiled_verdict {sc : ScriptContext} (sane : SaneFragment sc) (tx : Transaction)
    (i : Nat) (amount : UInt64) (ctx : TxContext) (f : CoreVerificationFlags)
    (key : CoreKeyPathChecker) (bytes pub : ByteArray) (args suffix : Witness)
    (serialized : CompiledScriptBytes sane.checked.fragment bytes)
    (spend : CompiledScriptSpend sc bytes pub suffix) (enabled : f.witness = true)
    (taproot : sc = .tapscript → f.taproot = true)
    (path : OnWitness sc tx i amount (compile sane.checked.fragment) ctx f bytes args suffix) :
    coreVerifyScript f ctx (transactionSignatureOracle tx i amount) key ByteArray.empty pub (args ++ suffix) =
      coreVerifyScript f ctx modelFamily key ByteArray.empty pub (args ++ suffix) := by
  obtain ⟨ser, hashes⟩ := serialized
  have small := compile_pushSize_le (fun data => by rw [hashes data]; decide) sane.checked.wellFormed
  have enc := CoreTapscriptEncoding.of_serializeScript _ bytes
    (fun el mem => by have := small el mem; omega) ser
  cases sc with
  | p2wsh =>
    obtain ⟨rfl, rfl, truth⟩ := spend
    let req := coreP2WSHRequest args bytes
    have raw : executeCoreScript f ctx (transactionSignatureOracle tx i amount) req =
        executeCoreScript f ctx modelFamily req := by
      by_cases size : bytes.size ≤ 10000
      · rw [executeCoreScript_eq_runtime_witnessV0 _ _ _ _ _ rfl size enc,
          executeCoreScript_eq_runtime_witnessV0 _ _ modelFamily _ _ rfl size enc]
        exact congrArg coreRuntimeResult (runtime_model tx i amount .witnessV0 bytes _ _ _ _ path)
      · simp [executeCoreScript, req, coreP2WSHRequest, show bytes.size > 10000 by omega,
          show (SignatureVersion.witnessV0 != .tapscript) = true by decide]
    have inner := witness_congr f req raw
    unfold coreVerifyScript verifyScriptWith
    rw [verifyCoreScripts_p2wsh_eq _ _ _ _ _ _ truth enabled,
      verifyCoreScripts_p2wsh_eq _ _ modelFamily _ _ _ truth enabled]
    simpa [verifyCoreWitnessProgram, sha256_size, List.reverse_append, req, coreP2WSHRequest,
      bind, Except.bind, pure, Except.pure] using inner
  | tapscript =>
    obtain ⟨output, control, root, rfl, rfl, committed, truth⟩ := spend
    obtain ⟨size, noAnnex⟩ := taprootCommitment_not_annex committed
    let req := coreTaprootRequest args bytes control
    have raw : executeCoreScript f ctx (transactionSignatureOracle tx i amount) req =
        executeCoreScript f ctx modelFamily req := by
      rw [executeCoreScript_eq_runtime _ _ _ _ _ rfl enc,
        executeCoreScript_eq_runtime _ _ modelFamily _ _ rfl enc]
      apply congrArg coreRuntimeResult
      apply runtime_model
      simpa [req, coreTaprootRequest, initialValidationWeight, validationWeightOffset,
        OnWitness, compiledScriptContext, coreTapscriptContext, Nat.add_comm] using path
    have inner := witness_congr f req raw
    unfold coreVerifyScript verifyScriptWith
    rw [verifyCoreScripts_taproot_eq _ _ _ _ _ _ size truth (by simp [enabled]),
      verifyCoreScripts_taproot_eq _ _ modelFamily _ _ _ size truth (by simp [enabled])]
    simpa [verifyCoreWitnessProgram, size, taproot rfl, List.reverse_append, noAnnex, committed,
      req, coreTaprootRequest, bind, Except.bind, Except.mapError, pure, Except.pure] using inner

/-- Data and existing non-oracle premises for a generated native spend.
The context is constructed from the same input and spent outputs as its
signatures, message, amount and timelocks. -/
structure NativeSpend (sc : ScriptContext) where
  sane : SaneFragment sc
  tx : Transaction
  spent : Array TxOutput
  index : Nat
  env : SatEnv
  f : CoreVerificationFlags
  ctx : TxContext
  bytes : ByteArray
  suffix : Witness
  setup : TxContext.fromTaproot ⟨tx, spent, index, none, .keyPath⟩ .base = .ok ctx
  emptySig : tx.inputs[index]!.scriptSig = ByteArray.empty
  serialized : CompiledScriptBytes sane.checked.fragment bytes
  spend : CompiledScriptSpend sc bytes spent[index]!.scriptPubKey suffix
  witness : f.witness = true
  taproot : sc = .tapscript → f.taproot = true
  locktime : f.script.checkLockTimeVerify = true
  sequence : f.script.checkSequenceVerify = true
  flags : ModeledContextFlags sc f.script
  sound : env.Sound
  encoding : env.EncodingSound f.script
  context : env.txCtx = compiledScriptContext sc ctx bytes

abbrev NativeSpend.OnPath {sc} (s : NativeSpend sc) (args : Witness) :=
  OnWitness sc s.tx s.index s.spent[s.index]!.amount (compile s.sane.checked.fragment)
    s.ctx s.f s.bytes args s.suffix

private abbrev NativeSpend.keyPath {sc} (s : NativeSpend sc) :=
  checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr ⟨s.tx, s.spent, s.index, none, .keyPath⟩

private theorem NativeSpend.modelRun {sc} (s : NativeSpend sc) :
    CompiledScriptRun sc s.env s.f s.ctx modelFamily s.bytes :=
  ⟨s.witness, s.taproot, s.locktime, s.sequence, s.flags, s.sound, s.encoding, s.context,
    CryptoOracle.model_refines⟩

private theorem NativeSpend.transport {sc} (s : NativeSpend sc) (args : Witness) (path : s.OnPath args) :
    verifyTransactionInput s.f s.tx s.spent s.index (args ++ s.suffix) =
    (coreVerifyScript s.f s.ctx modelFamily s.keyPath ByteArray.empty s.spent[s.index]!.scriptPubKey
      (args ++ s.suffix)).mapError .verification := by
  rw [verifyTransactionInput_eq_core]
  simp only [s.setup, s.emptySig, compiled_verdict s.sane _ _ _ s.ctx s.f _ _ _ _ _
    s.serialized s.spend s.witness s.taproot path]

theorem transaction_satisfaction {sc} (s : NativeSpend sc) (args : Witness) (path : s.OnPath args)
    (generated : satisfyFinal s.sane.checked.fragment s.env = some args) :
    verifyTransactionInput s.f s.tx s.spent s.index (args ++ s.suffix) = .ok () := by
  have sat : CompiledSatisfaction sc := by cases sc <;> first | exact p2wshSatisfaction | exact tapscriptSatisfaction
  rw [s.transport args path, sat s.sane _ _ _ _ _ _ _ _ _ s.serialized s.spend s.modelRun generated]
  rfl

theorem transaction_dissatisfaction {sc} (s : NativeSpend sc) (args : Witness) (path : s.OnPath args)
    (valid : ValidDissatisfiableMiniscript sc s.sane.checked.fragment)
    (generated : dissatisfy s.sane.checked.fragment s.env = some args) :
    verifyTransactionInput s.f s.tx s.spent s.index (args ++ s.suffix) = .error (.verification (.script .evalFalse)) := by
  have dsat : CompiledDissatisfaction sc := by cases sc <;> first | exact p2wshDissatisfaction | exact tapscriptDissatisfaction
  rw [s.transport args path, dsat s.sane _ _ _ _ _ _ _ _ _ s.serialized s.spend s.modelRun valid generated]
  rfl

theorem transaction_resources {sc} (s : NativeSpend sc) (args : Witness) (path : s.OnPath args)
    (generated : satisfy s.sane.checked.fragment s.env = some args ∨ dissatisfy s.sane.checked.fragment s.env = some args)
    {e} (failed : verifyTransactionInput s.f s.tx s.spent s.index (args ++ s.suffix) = .error (.verification e)) :
    e.isResourceLimit = false := by
  have resources : CompiledResourceLimits sc := by
    cases sc <;> first | exact p2wshResourceLimits | exact tapscriptResourceLimits
  rw [s.transport args path] at failed
  apply resources s.sane _ _ _ _ _ _ _ s.keyPath _ s.serialized s.spend s.modelRun generated e
  unfold Except.mapError at failed
  split at failed <;> simp_all

open WitnessMaterial in
theorem transaction_unique {sc} (s : NativeSpend sc) (args other : Witness) (path : s.OnPath other)
    (generated : satisfyFinal s.sane.checked.fragment s.env = some args)
    (checks : let o := transactionSignatureOracle s.tx s.index s.spent[s.index]!.amount s.env.txCtx.sigVersion s.bytes
      AgreesOn o s.env.txCtx s.sane.checked.fragment (args ++ other) ∧
      thirdPartyCheck o s.env.txCtx s.sane.checked.fragment args other = true ∧
      slotCheck o s.env s.sane.checked.fragment args = true ∧
      (sc = .p2wsh → roleCheck o s.env s.f.script s.sane.checked.fragment args = true))
    (accepted : verifyTransactionInput s.f s.tx s.spent s.index (other ++ s.suffix) = .ok ()) : other = args := by
  have unique : CompiledNonMalleability sc := by
    cases sc <;> first | exact p2wshNonMalleability | exact tapscriptNonMalleability
  obtain ⟨agree, third, slots, roles⟩ := checks
  have published := agree.restrict (ys := args) (fun _ h => List.mem_append_left _ h)
  have candidate := (thirdParty_iff (agree.restrict (ys := other) (fun _ h => List.mem_append_right _ h))).mp third
  have recover := (slotCheck_iff published).mp slots
  apply unique s.sane _ _ _ _ _ _ _ s.keyPath _ _ s.serialized s.spend s.modelRun generated
  · cases sc <;> first | exact ⟨candidate, recover, (roleCheck_iff published).mp (roles rfl)⟩ | exact ⟨candidate, recover⟩
  · rw [s.transport other path] at accepted
    unfold Except.mapError at accepted
    split at accepted <;> simp_all

end LeanMiniscript.Extraction.TransactionOracleTrace
