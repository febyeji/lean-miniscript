import LeanMiniscript.Psbt.FinalizerVerificationProofs
import LeanMiniscript.Extraction.TaprootTransactionProofs

namespace LeanMiniscript.Psbt

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Miniscript
open LeanMiniscript.Extraction CoreScriptExecution

private theorem compiled_output {key tree compiled}
    (compiledEq : compileOutputDescriptor (.tr key tree) = .ok compiled) :
    ∃ output, compiled.taprootOutputKey = some output ∧
      compiled.scriptPubKey = ByteArray.mk #[0x51, 0x20] ++ output ∧ output.size = 32 := by
  cases tree with
  | some tree =>
    obtain ⟨output, _, found, _⟩ := compileOutputDescriptor_taprootCommitments compiledEq
    exact ⟨output, found, compileOutputDescriptor_taprootScriptPubKey compiledEq found⟩
  | none =>
    simp only [compileOutputDescriptor, bind, Except.bind, pure, Except.pure] at compiledEq
    split at compiledEq
    · cases compiledEq
    · split at compiledEq <;> cases compiledEq
      refine ⟨_, rfl, rfl, ?_⟩
      change ((List.range 32).toArray.map _).size = 32
      simp

private theorem keyPath_checks {config tx spent index output signature}
    (valid : keyPathValid config tx spent index output signature = true) :
    checkSchnorrSignatureEncoding signature = .ok () ∧
      ∃ digest, taprootSignatureHash { transaction := tx, spentOutputs := spent, inputIndex := index }
          (if signature.size == 65 then signature[64]! else 0) = .ok digest ∧
        config.oracle.checkSchnorrSig (signature.extract 0 64) output digest = true := by
  unfold keyPathValid at valid
  split at valid <;> try contradiction
  split at valid <;> try contradiction
  exact ⟨by assumption, _, by assumption, valid⟩

/-- Every raw instruction rebinds the signature version, annex, leaf and
CODESEPARATOR position from the execution request. -/
private theorem execute_congr {a b : TxContext} (flags : CoreVerificationFlags)
    (oracle : CryptoOracle)
    (same : ∀ req state, instructionContext a req state = instructionContext b req state) :
    executeCoreScript flags a (fun _ _ => oracle) = executeCoreScript flags b (fun _ _ => oracle) := by
  funext req
  have step (state ins) : coreRawStep flags a (fun _ _ => oracle) req state ins =
      coreRawStep flags b (fun _ _ => oracle) req state ins := by
    unfold coreRawStep
    rw [same]
  have loop (fuel state) : executeCoreRawLoop flags a (fun _ _ => oracle) req fuel state =
      executeCoreRawLoop flags b (fun _ _ => oracle) req fuel state := by
    induction fuel generalizing state with
    | zero => rfl
    | succ n ih => simp only [executeCoreRawLoop, step, ih]
  simp only [executeCoreScript, loop]

private theorem executor_for_leaf {tx spent index script base leaf} (flags : CoreVerificationFlags)
    (oracle : CryptoOracle)
    (native : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok base)
    (prepared : TxContext.fromTaproot {
        transaction := tx, spentOutputs := spent, inputIndex := index
        spendPath := .scriptPath script 0xc0 0xffffffff } = .ok leaf) :
    executeCoreScript flags leaf (fun _ _ => oracle) =
      executeCoreScript flags base (fun _ _ => oracle) := by
  unfold TxContext.fromTaproot at native prepared
  simp only [bind, Except.bind] at native prepared
  split at native <;> try contradiction
  split at prepared <;> try contradiction
  cases native
  cases prepared
  apply execute_congr
  intro req state
  unfold instructionContext
  split <;> rfl

/-- A finalized Taproot witness passes the native transaction verifier for
the unsigned transaction and prevouts read from this PSBT. The caller selects
active witness/Taproot rules, a valid sighash context and a truthy output program. -/
theorem TaprootFinalVerified.verifyNative {config decoded index input key tree final tx spent compiled ctx}
    (verified : TaprootFinalVerified config decoded index input key tree final)
    (compiledEq : compileOutputDescriptor (.tr key tree) = .ok compiled)
    (transaction : decoded.unsignedTransaction = .ok tx) (prevouts : decoded.spentOutputs = .ok spent)
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok ctx)
    (enabled : config.flags.witness = true) (taproot : config.flags.taproot = true)
    (truth : castToBool (compiled.scriptPubKey.extract 2 34) = true) :
    verifyNativeTaprootTransaction config.oracle config.flags tx spent index final.scriptSig
      compiled.scriptPubKey final.witness = .ok () := by
  obtain ⟨c, t, s, hc, ht, hs, _, sig, origin⟩ := verified
  have := Except.ok.inj (hc.symm.trans compiledEq)
  have := Except.ok.inj (ht.symm.trans transaction)
  have := Except.ok.inj (hs.symm.trans prevouts)
  subst c t s
  obtain ⟨output, selected, pub, width⟩ := compiled_output compiledEq
  have payload : compiled.scriptPubKey.extract 2 34 = output := by
    rw [pub]
    exact ByteArray.extract_append_eq_right rfl (by rw [width]; rfl)
  rw [payload] at truth
  rw [sig, pub]
  rcases origin with ⟨signature, _, valid, witness⟩ |
    ⟨i, prepared, program, root, _, out, _, commit, leafContext, _, accepted, witness⟩
  · rw [payload] at valid
    rw [witness]
    exact (verifyNativeTaprootTransaction_keyPath_iff _ _ _ _ _ _ _ none context width truth
      enabled taproot (by simp)).mpr (keyPath_checks valid)
  · cases Option.some.inj (out.symm.trans selected)
    rw [witness]
    apply (verifyNativeTaprootTransaction_scriptPath_iff _ _ _ _ _ _ _ _ _ _ context truth enabled
      taproot commit).mpr
    unfold PreparedDescriptorSatisfaction.verify at accepted
    rw [pub, executor_for_leaf _ _ context leafContext] at accepted
    exact verifyCoreWitnessProgram_scriptPath_inversion _ _ _ _ _ _ _ _ taproot commit
      (coreVerifyScript_taproot_inversion _ _ _ _ _ _ width truth enabled accepted)

/-- Every newly finalized P2TR input has native verification evidence at its
own prevout, subject to the key-path flag, truthiness and context requirements. -/
theorem Psbt.finalizeInput_tr_native_sound {config : FinalizerConfig} {psbt result : Psbt}
    {index key tree} (done : psbt.finalizeInput config index (.tr key tree) = .ok result)
    (enabled : config.flags.witness = true) (taproot : config.flags.taproot = true) :
    result = psbt ∨ ∃ decoded final, psbt.decode = .ok decoded ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) } ∧
      ∀ compiled tx spent ctx, compileOutputDescriptor (.tr key tree) = .ok compiled →
        decoded.unsignedTransaction = .ok tx → decoded.spentOutputs = .ok spent →
        TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } = .ok ctx →
        castToBool (compiled.scriptPubKey.extract 2 34) = true →
        verifyNativeTaprootTransaction config.oracle config.flags tx spent index final.scriptSig
          compiled.scriptPubKey final.witness = .ok () := by
  rcases Psbt.finalizeInput_tr_sound done with same | ⟨decoded, input, final, read, _, proof, written⟩
  · exact .inl same
  · exact .inr ⟨decoded, final, read, written, fun _ _ _ _ c t s ctx =>
      proof.verifyNative c t s ctx enabled taproot⟩

end LeanMiniscript.Psbt
