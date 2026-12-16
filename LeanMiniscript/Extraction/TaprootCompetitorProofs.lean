import LeanMiniscript.Extraction.NativeTransactionSpendProofs
import LeanMiniscript.Extraction.TaprootScriptPathProofs

namespace LeanMiniscript.Extraction.NativeTransaction.Spend

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Miniscript
open WitnessMaterial GeneratorEnvironment

variable {fixedAnnex : Option ByteArray}

def outputKey (s : Spend .tapscript fixedAnnex) := s.spent[s.i]!.scriptPubKey.extract 2 34

private theorem outputShape (s : Spend .tapscript fixedAnnex) :
    s.spent[s.i]!.scriptPubKey = ⟨#[0x51, 0x20]⟩ ++ s.outputKey ∧
    s.outputKey.size = 32 ∧ castToBool s.outputKey = true := by
  obtain ⟨output, _, _, pub, _, committed, truth⟩ := s.spend
  have width := (taprootCommitment_not_annex committed).1
  have key : s.outputKey = output := by
    unfold outputKey
    rw [pub]
    exact ByteArray.extract_append_eq_right rfl (by rw [width]; rfl)
  exact key.symm ▸ ⟨pub, width, truth⟩

private abbrev executor (s : Spend .tapscript fixedAnnex) :=
  executeCoreScript s.f s.ctx (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount)

private abbrev checker (s : Spend .tapscript fixedAnnex) :=
  checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr ⟨s.tx, s.spent, s.i, none, .keyPath⟩

private theorem dispatch (s : Spend .tapscript fixedAnnex) (w : Witness) :
    verifyTransactionInput s.f s.tx s.spent s.i w = .ok () ↔
      verifyCoreWitnessProgram s.executor s.f w 1 s.outputKey false s.checker = .ok () := by
  obtain ⟨pub, width, truth⟩ := s.outputShape
  rw [verifyTransactionInput_eq_core]
  simp only [s.setup, s.emptySig]
  unfold coreVerifyScript verifyScriptWith
  rw [pub, verifyCoreScripts_taproot_eq _ _ _ _ _ _ width truth (by simp [s.witness])]
  cases verifyCoreWitnessProgram s.executor s.f w 1 s.outputKey false s.checker <;> simp [Except.mapError]

/-- Acceptance for a competing script path authenticates its own leaf and control
block, even when its script, control and optional annex all differ from the generator's.
A current leaf executes with this witness's annex and serialized budget. -/
theorem competingScriptPath_iff (s : Spend .tapscript fixedAnnex) (other : Witness)
    (script control : ByteArray) (annex : Option ByteArray) (wire : ScriptPathAnnex control annex) :
    verifyTransactionInput s.f s.tx s.spent s.i (other ++ [script, control] ++ annex.toList) = .ok () ↔
      ∃ c, verifyTaprootControlBlock s.outputKey script control = .ok c ∧
        (if c.leafVersion = 0xc0 then
          executeCoreWitnessScript s.executor s.f (scriptPathRequest other script control annex c.leafHash) = .ok ()
        else s.f.discourageUpgradableTaprootVersion = false) := by
  rw [s.dispatch, verifyCoreWitnessProgram_scriptPath_eq _ _ _ _ _ _ _ _
    s.outputShape.2.1 (s.taproot rfl) wire]
  cases checked : verifyTaprootControlBlock s.outputKey script control with
  | error e => cases e <;> simp
  | ok c =>
    by_cases ver : c.leafVersion = 0xc0 <;> cases s.f.discourageUpgradableTaprootVersion <;> simp [ver]

/-- A singleton after annex removal requires the key-path signature for the same
transaction and output key, with the candidate's annex in the signing context. -/
theorem competingKeyPath_iff (s : Spend .tapscript fixedAnnex) (sig : ByteArray) (annex : Option ByteArray)
    (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50) :
    verifyTransactionInput s.f s.tx s.spent s.i ([sig] ++ annex.toList) = .ok () ↔
      s.checker sig s.outputKey annex = .ok () := by
  rw [s.dispatch]
  have width := s.outputShape.2.1
  have enabled := s.taproot rfl
  cases annex with
  | none => simp [verifyCoreWitnessProgram, width, enabled]
  | some a =>
    obtain ⟨positive, byte⟩ := tag a rfl
    rw [getElem!_pos a 0 positive] at byte
    simp [verifyCoreWitnessProgram, width, enabled, positive, byte]

theorem emptyCompetitor_rejected (s : Spend .tapscript fixedAnnex) :
    verifyTransactionInput s.f s.tx s.spent s.i [] ≠ .ok () := by
  rw [ne_eq, s.dispatch]
  simp [verifyCoreWitnessProgram, s.outputShape.2.1, s.taproot rfl, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- For any successful sighash mode, adding a tagged annex changes the signing
preimage even before hashing. Its serialized vector contributes one SHA256 digest. -/
theorem annexMessage_size {ctx : TaprootSigHashContext} {mode : UInt8} {annex plain tagged : ByteArray}
    (withoutAnnex : taprootSignatureMessage { ctx with annex := none } mode = .ok plain)
    (withAnnex : taprootSignatureMessage { ctx with annex := some annex } mode = .ok tagged) :
    tagged.size = plain.size + 32 := by
  cases modeOk : validTaprootHashType mode
  · simp [taprootSignatureMessage, modeOk, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at withoutAnnex
  simp only [taprootSignatureMessage, modeOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at withoutAnnex withAnnex
  cases h : validateTaprootContext { ctx with annex := none } <;> simp only [h, reduceCtorEq] at withoutAnnex
  cases k : validateTaprootContext { ctx with annex := some annex } <;> simp only [k, reduceCtorEq] at withAnnex
  cases single : (taprootOutputType mode == 3 && decide (ctx.inputIndex ≥ ctx.transaction.outputs.size)) <;>
    simp_all only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Except.ok.injEq]
  subst plain tagged
  have byteSize (b : UInt8) : (ByteArray.mk #[b]).size = 1 := rfl
  simp only [ByteArray.size_append, ByteArray.size_empty, byteSize, sha256_size]
  omega

variable {annex : Option ByteArray}

private theorem leafWire {control : ByteArray} (current : control[0]! &&& 0xfe = 0xc0)
    (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50) : ScriptPathAnnex control annex := by
  cases annex with
  | some a => exact tag a rfl
  | none =>
    rintro ⟨_, byte⟩
    rw [byte] at current
    exact (by decide : (0x50 : UInt8) &&& 0xfe ≠ 0xc0) current

private theorem leafAgreement (s : Spend .tapscript annex) :
    @CryptoOracle.RefinesModel ⟨s.oracle⟩
      (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount .tapscript s.bytes) := by
  have version : s.env.txCtx.sigVersion = .tapscript := by rw [s.context]; rfl
  have agreement := @CryptoOracle.model_refines ⟨s.oracle⟩
  change @CryptoOracle.RefinesModel ⟨s.oracle⟩
    (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount s.env.txCtx.sigVersion s.bytes) at agreement
  rwa [version] at agreement

private theorem leafEncoding (s : Spend .tapscript annex) :
    CoreTapscriptEncoding s.bytes 0 (@compile ⟨s.oracle⟩ s.sane.checked.fragment) ∧
    ∀ e ∈ @compile ⟨s.oracle⟩ s.sane.checked.fragment, e.pushSize ≤ maxScriptElementSize := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  have bytes : CompiledScriptBytes s.sane.checked.fragment s.bytes :=
    compiledBytes _ _ _ _ _ s.serialized
  have small := compiled_pushes_on_keyHashes bytes.2 s.sane.checked.wellFormed
  exact ⟨CoreTapscriptEncoding.of_serializeScript _ _ (fun e h => by have := small e h; omega) bytes.1,
    fun e h => Nat.le_trans (small e h) (by decide)⟩

/-- The published satisfaction runs with the budget of its own opening and
the same optional annex that was used to check the provider's signatures. -/
theorem satisfactionAtLeaf (s : Spend .tapscript annex) {args : Witness}
    (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50)
    (gen : satisfyFinal s.sane.checked.fragment s.env = some args) :
    verifyTransactionInput s.f s.tx s.spent s.i (args ++ s.suffix ++ annex.toList) = .ok () := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  obtain ⟨output, control, root, pub, suffix, committed, _⟩ := s.spend
  have key := (ByteArray.append_right_inj _).mp (s.outputShape.1.symm.trans pub)
  subst output
  have wire := leafWire (taprootCommitment_shape committed).2.1 tag
  rw [suffix, s.competingScriptPath_iff _ _ _ _ wire]
  refine ⟨_, committed, ?_⟩
  simp only [↓reduceIte]
  obtain ⟨sound, enc, rows⟩ := generatorMaterial s.material
  have generated : satisfyFinal s.sane.checked.fragment (concreteEnv s.sane.checked.fragment s.env) =
      some args := by simpa only [satisfyFinal, rows] using gen
  have version : ModeledContextVersion .tapscript s.env.txCtx := by rw [s.context]; rfl
  have sizes := satisfyFinal_itemsBounded s.sane.validMiniscript sound enc version s.flags generated
  obtain ⟨encoded, pushes⟩ := s.leafEncoding
  obtain ⟨top, remaining, completed, truth, count⟩ :=
    s.sane.tapscript_satisfyFinal_runtime_complete_witness sound enc version s.flags generated
      s.leafAgreement pushes (fullWitness := args ++ [s.bytes, control] ++ annex.toList)
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  let request := scriptPathRequest args s.bytes control annex (tapleafHash s.bytes 0xc0)
  have context : (concreteEnv s.sane.checked.fragment s.env).txCtx =
      coreTapscriptContext s.ctx request := s.context
  rw [context] at completed
  exact executeCoreWitnessScript_of_runtime s.f s.ctx
    (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount) request (compile s.sane.checked.fragment)
    rfl encoded (by simpa [request, scriptPathRequest] using count)
    (by simpa [request, scriptPathRequest, Witness.ItemsBounded] using sizes)
    (by simpa only [request, scriptPathRequest, SaneFragment.compile, compileChecked,
      initialValidationWeight, validationWeightOffset, Nat.add_comm, Witness.toInitialStack] using completed)
    truth

/-- An accepted opening at the same 0xc0 leaf and optional tagged annex
recovers the published arguments. Only the competitor's own serialized
witness funds its execution. The two control blocks may differ. -/
theorem uniqueAtLeafWithAnnex (s : Spend .tapscript annex) {args other : Witness} (control : ByteArray)
    (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50)
    (gen : satisfyFinal s.sane.checked.fragment s.env = some args)
    (knowledge : ThirdPartyKnowledge s.oracle s.env.txCtx s.sane.checked.fragment args other)
    (slots : slotCheck s.oracle s.env s.sane.checked.fragment args = true)
    (current : control[0]! &&& 0xfe = 0xc0)
    (accepted : verifyTransactionInput s.f s.tx s.spent s.i
      (other ++ [s.bytes, control] ++ annex.toList) = .ok ()) :
    other = args := by
  letI : PrimitiveModel := ⟨s.oracle⟩
  obtain ⟨c, verified, executed⟩ :=
    (s.competingScriptPath_iff other s.bytes control annex (leafWire current tag)).mp accepted
  have ver := (taprootCommitment_shape verified).2.1.symm.trans current
  rw [if_pos ver] at executed
  let request := scriptPathRequest other s.bytes control annex c.leafHash
  have encoded := s.leafEncoding.1
  obtain ⟨_, sizes, top, ran, truth⟩ := executeCoreWitnessScript_tapscript_inversion
    s.executor s.f request (compile s.sane.checked.fragment) rfl encoded executed
  obtain ⟨alt, evaluated⟩ := executeCoreScript_eval_success s.f s.ctx
    (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount) request (compile s.sane.checked.fragment)
    rfl s.locktime s.sequence encoded s.leafAgreement [top] ran
  have context : s.env.txCtx = coreTapscriptContext s.ctx request := s.context
  rw [← context] at evaluated
  obtain ⟨sound, enc, rows⟩ := generatorMaterial s.material
  have generated : satisfyFinal s.sane.checked.fragment (concreteEnv s.sane.checked.fragment s.env) =
      some args := by simpa only [satisfyFinal, rows] using gen
  have version : ModeledContextVersion .tapscript s.env.txCtx := by rw [s.context]; rfl
  have frame : TapscriptWitness.ExecutionContext s.sane s.sane.checked.fragment
      (concreteEnv s.sane.checked.fragment s.env) s.f.script args other other :=
    ⟨sound, version, s.flags, satisfyFinal_some_satisfy generated, knowledge.witness,
      (hashSlotRecovery_iff ..).mp slots, fun _ h => h, fun _ h => h, fun _ h => h⟩
  obtain ⟨_, _, typed⟩ := s.sane.validMiniscript
  exact TapscriptRecovery.root_frame s.sane typed frame enc sizes top
    (Miniscript.Eval.compile_erase_altStack (fragment := s.sane.checked.fragment) evaluated) truth

/-- At the generated leaf with no annex, any accepted third-party arguments are
the generated arguments. Acceptance authenticates the competitor's control block;
its bytes, Merkle path and contribution to the validation budget may differ. -/
theorem uniqueAtLeaf (s : Spend .tapscript) {args other : Witness} (control : ByteArray)
    (gen : satisfyFinal s.sane.checked.fragment s.env = some args)
    (knowledge : ThirdPartyKnowledge s.oracle s.env.txCtx s.sane.checked.fragment args other)
    (slots : slotCheck s.oracle s.env s.sane.checked.fragment args = true)
    (current : control[0]! &&& 0xfe = 0xc0)
    (accepted : verifyTransactionInput s.f s.tx s.spent s.i (other ++ [s.bytes, control]) = .ok ()) :
    other = args := by
  exact s.uniqueAtLeafWithAnnex control (by simp) gen knowledge slots current
    (by simpa only [Option.toList, List.append_nil] using accepted)

end LeanMiniscript.Extraction.NativeTransaction.Spend
