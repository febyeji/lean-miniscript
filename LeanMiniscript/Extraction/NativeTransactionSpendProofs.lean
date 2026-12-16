import LeanMiniscript.Extraction.NativeTransactionMaterialProofs

namespace LeanMiniscript.Extraction.NativeTransaction

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Miniscript
open WitnessMaterial GeneratorEnvironment

/-- One native P2WSH or committed Tapscript input. For Tapscript, `suffix`
contains the script and control block. The optional annex follows them on
the wire and enters the provider's signing context. -/
structure Spend (sc : ScriptContext) (annex : Option ByteArray := none) where
  sane : SaneFragment sc
  tx : Transaction
  spent : Array TxOutput
  i : Nat
  env : SatEnv
  f : CoreVerificationFlags
  ctx : TxContext
  bytes : ByteArray
  suffix : Witness
  setup : TxContext.fromTaproot ⟨tx, spent, i, none, .keyPath⟩ .base = .ok ctx
  emptySig : tx.inputs[i]!.scriptSig = ByteArray.empty
  serialized : serializeScript (compileConcrete sane.checked.fragment) = .ok bytes
  spend : CompiledScriptSpend sc bytes spent[i]!.scriptPubKey suffix
  witness : f.witness = true
  taproot : sc = .tapscript → f.taproot = true
  locktime : f.script.checkLockTimeVerify = true
  sequence : f.script.checkSequenceVerify = true
  flags : ModeledContextFlags sc f.script
  context : env.txCtx = compiledScriptContext sc ctx bytes annex
  material : materialOK (transactionSignatureOracle tx i spent[i]!.amount env.txCtx.sigVersion bytes)
    f.script sane.checked.fragment env = true

namespace Spend

abbrev oracle {sc annex} (s : Spend sc annex) :=
  transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount s.env.txCtx.sigVersion s.bytes

private abbrev restricted {sc} (s : Spend sc) := concreteEnv s.sane.checked.fragment s.env
private abbrev keyPath {sc} (s : Spend sc) :=
  checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr ⟨s.tx, s.spent, s.i, none, .keyPath⟩

private theorem run {sc} (s : Spend sc) :
    @CompiledScriptRun ⟨s.oracle⟩ sc s.restricted s.f s.ctx
      (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount) s.bytes := by
  obtain ⟨sound, enc, _⟩ := generatorMaterial s.material
  refine ⟨s.witness, s.taproot, s.locktime, s.sequence, s.flags, sound, enc, s.context, ?_⟩
  rw [← s.context]
  exact @CryptoOracle.model_refines ⟨s.oracle⟩

private theorem bytesCompiled {sc} (s : Spend sc) :
    @CompiledScriptBytes ⟨s.oracle⟩ s.sane.checked.fragment s.bytes :=
  compiledBytes _ _ _ _ _ s.serialized

private theorem verdict {sc} (s : Spend sc) (args : Witness) :
    verifyTransactionInput s.f s.tx s.spent s.i (args ++ s.suffix) =
    (coreVerifyScript s.f s.ctx (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount)
      s.keyPath ByteArray.empty s.spent[s.i]!.scriptPubKey (args ++ s.suffix)).mapError .verification := by
  rw [verifyTransactionInput_eq_core]
  simp only [s.setup, s.emptySig]

theorem satisfaction {sc} (s : Spend sc) {args : Witness}
    (gen : satisfyFinal s.sane.checked.fragment s.env = some args) :
    verifyTransactionInput s.f s.tx s.spent s.i (args ++ s.suffix) = .ok () := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  have sat : CompiledSatisfaction sc := by cases sc <;> first | exact p2wshSatisfaction | exact tapscriptSatisfaction
  have rows := (generatorMaterial s.material).2.2
  rw [s.verdict, sat s.sane _ _ _ _ _ _ _ _ _ s.bytesCompiled s.spend s.run (by simpa only [satisfyFinal, restricted, rows] using gen)]
  rfl

theorem dissatisfaction {sc} (s : Spend sc) {args : Witness}
    (valid : ValidDissatisfiableMiniscript sc s.sane.checked.fragment)
    (gen : dissatisfy s.sane.checked.fragment s.env = some args) :
    verifyTransactionInput s.f s.tx s.spent s.i (args ++ s.suffix) = .error (.verification (.script .evalFalse)) := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  have dsat : CompiledDissatisfaction sc := by cases sc <;> first | exact p2wshDissatisfaction | exact tapscriptDissatisfaction
  have rows := (generatorMaterial s.material).2.2
  rw [s.verdict, dsat s.sane _ _ _ _ _ _ _ _ _ s.bytesCompiled s.spend s.run valid (by simpa only [dissatisfy, restricted, rows] using gen)]
  rfl

theorem resources {sc} (s : Spend sc) {args : Witness} {e : CoreVerificationError}
    (gen : satisfy s.sane.checked.fragment s.env = some args ∨ dissatisfy s.sane.checked.fragment s.env = some args)
    (failed : verifyTransactionInput s.f s.tx s.spent s.i (args ++ s.suffix) = .error (.verification e)) :
    e.isResourceLimit = false := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  have limits : CompiledResourceLimits sc := by cases sc <;> first | exact p2wshResourceLimits | exact tapscriptResourceLimits
  have rows := (generatorMaterial s.material).2.2
  apply limits s.sane _ _ _ _ _ _ _ s.keyPath _ s.bytesCompiled s.spend s.run
    (by simpa only [satisfy, dissatisfy, restricted, rows] using gen) e
  rw [s.verdict] at failed
  unfold Except.mapError at failed
  split at failed <;> simp_all

theorem unique {sc} (s : Spend sc) {args other : Witness}
    (gen : satisfyFinal s.sane.checked.fragment s.env = some args)
    (knowledge : ThirdPartyKnowledge s.oracle s.env.txCtx s.sane.checked.fragment args other)
    (slots : slotCheck s.oracle s.env s.sane.checked.fragment args = true)
    (roles : sc = .p2wsh → roleCheck s.oracle s.env s.f.script s.sane.checked.fragment args = true)
    (accepted : verifyTransactionInput s.f s.tx s.spent s.i (other ++ s.suffix) = .ok ()) : other = args := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  have recover : CompiledNonMalleability sc := by
    cases sc <;> first | exact p2wshNonMalleability | exact tapscriptNonMalleability
  have rows := (generatorMaterial s.material).2.2
  apply recover s.sane _ _ _ _ _ _ _ s.keyPath _ _ s.bytesCompiled s.spend s.run
    (by simpa only [satisfyFinal, restricted, rows] using gen)
  · have slot := (hashSlotRecovery_iff ..).mp slots
    cases sc <;> first
      | exact ⟨knowledge.witness, slot, (roleSeparation_iff ..).mp (roles rfl)⟩
      | exact ⟨knowledge.witness, slot⟩
  · rw [s.verdict] at accepted
    unfold Except.mapError at accepted
    split at accepted <;> simp_all

end Spend
end LeanMiniscript.Extraction.NativeTransaction
