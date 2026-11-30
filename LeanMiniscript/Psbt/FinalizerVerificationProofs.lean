import LeanMiniscript.Psbt.FinalizerProofs
import LeanMiniscript.Psbt.ProofSupport

namespace LeanMiniscript.Psbt

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Script

/-- Preparation uses the compiled descriptor, selected UTXO, and unsigned
transaction read from this PSBT. -/
theorem prepareFinalization_spec {decoded : DecodedPsbt} {index : Nat}
    {descriptor : OutputDescriptor} {prepared : FinalizationContext}
    (result : prepareFinalization decoded index descriptor = .ok prepared) :
    compileOutputDescriptor descriptor = .ok prepared.compiled ∧
      decoded.spentOutput index = .ok prepared.spent ∧
      decoded.unsignedTransaction = .ok prepared.transaction := by
  unfold prepareFinalization compileDescriptor liftPsbt at result
  cases hc : compileOutputDescriptor descriptor <;>
    simp only [hc, Except.mapError, bind, Except.bind] at result
  · contradiction
  cases hs : decoded.spentOutput index <;>
    simp only [hs] at result
  · contradiction
  cases ht : decoded.unsignedTransaction <;>
    simp only [ht, pure, Except.pure] at result
  · contradiction
  cases result
  exact ⟨rfl, rfl, rfl⟩

/-- The output check succeeds exactly when the selected UTXO matches the descriptor. -/
theorem checkFinalizerOutput_eq_ok {compiled : CompiledDescriptor} {spent : TxOutput} :
    checkFinalizerOutput compiled spent = .ok () ↔
      spent.scriptPubKey = compiled.scriptPubKey := by
  simp [checkFinalizerOutput, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- A legacy final input commits to the descriptor output and passes the
transaction-backed script-pair verifier with an empty witness. -/
def LegacyFinalVerified (config : FinalizerConfig) (decoded : DecodedPsbt)
    (index : Nat) (descriptor : OutputDescriptor) (final : FinalInput) : Prop :=
  ∃ prepared, prepareFinalization decoded index descriptor = .ok prepared ∧
    prepared.spent.scriptPubKey = prepared.compiled.scriptPubKey ∧
    final.witness = [] ∧
    verifyLegacyFinal config prepared.transaction index prepared.compiled final = .ok ()

theorem finalizeLegacySingle_verified {config : FinalizerConfig} {decoded : DecodedPsbt}
    {index : Nat} {input : InputFields} {descriptor : OutputDescriptor} {key : PubKey}
    {pkh : Bool} {final : FinalInput}
    (result : finalizeLegacySingle config decoded index input descriptor key pkh = .ok final) :
    LegacyFinalVerified config decoded index descriptor final := by
  unfold finalizeLegacySingle at result
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨compiled, spent, tx⟩, prepared, result⟩
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨⟩, checked, result⟩
  refine ⟨⟨compiled, spent, tx⟩, prepared, checkFinalizerOutput_eq_ok.mp checked, ?_⟩
  simp only [bind, Except.bind] at result
  repeat' (split at result <;> try simp_all [throw, throwThe, MonadExceptOf.throw])
  all_goals cases result; exact ⟨rfl, by assumption⟩

theorem finalizeLegacyMulti_verified {config : FinalizerConfig} {decoded : DecodedPsbt}
    {index : Nat} {input : InputFields} {descriptor : OutputDescriptor}
    {threshold : Nat} {keys : List PubKey} {final : FinalInput}
    (result : finalizeLegacyMulti config decoded index input descriptor threshold keys = .ok final) :
    LegacyFinalVerified config decoded index descriptor final := by
  unfold finalizeLegacyMulti at result
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨compiled, spent, tx⟩, prepared, result⟩
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨⟩, checked, result⟩
  refine ⟨⟨compiled, spent, tx⟩, prepared, checkFinalizerOutput_eq_ok.mp checked, ?_⟩
  simp only [bind, Except.bind] at result
  repeat' (split at result <;> try simp_all [throw, throwThe, MonadExceptOf.throw])
  all_goals cases result; exact ⟨rfl, by assumption⟩

theorem finalizeLegacyFragment_verified {config : FinalizerConfig} {decoded : DecodedPsbt}
    {index : Nat} {input : InputFields} {descriptor : OutputDescriptor}
    {fragment : SurfaceFragment} {final : FinalInput}
    (result : finalizeLegacyFragment config decoded index input descriptor fragment = .ok final) :
    LegacyFinalVerified config decoded index descriptor final := by
  unfold finalizeLegacyFragment at result
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨compiled, spent, tx⟩, prepared, result⟩
  cases redeem : compiled.redeemScript with
  | none => simp [redeem, throw, throwThe, MonadExceptOf.throw] at result
  | some script =>
      simp only [redeem] at result
      rw [bind_eq_ok] at result
      rcases result with ⟨⟨⟩, checked, result⟩
      refine ⟨⟨compiled, spent, tx⟩, prepared, checkFinalizerOutput_eq_ok.mp checked, ?_⟩
      simp only [bind, Except.bind] at result
      repeat' (split at result <;> try simp_all [throw, throwThe, MonadExceptOf.throw])
      all_goals cases result; exact ⟨rfl, by assumption⟩

/-- A P2WPKH final input has the signature/key witness and the descriptor's
scriptSig, and passes verification using the selected UTXO amount. -/
def WpkhFinalVerified (config : FinalizerConfig) (decoded : DecodedPsbt)
    (index : Nat) (descriptor : OutputDescriptor) (key : PubKey) (final : FinalInput) : Prop :=
  ∃ prepared signature, prepareFinalization decoded index descriptor = .ok prepared ∧
    prepared.spent.scriptPubKey = prepared.compiled.scriptPubKey ∧
    final.witness = [signature, key.bytes] ∧
    final.scriptSig = (prepared.compiled.redeemScript.map pushData).getD ByteArray.empty ∧
    verifyWitnessV0Final config prepared.transaction index prepared.compiled final
      prepared.spent.amount = .ok ()

theorem finalizeWpkh_verified {config : FinalizerConfig} {decoded : DecodedPsbt}
    {index : Nat} {input : InputFields} {descriptor : OutputDescriptor} {key : PubKey}
    {final : FinalInput}
    (result : finalizeWpkh config decoded index input descriptor key = .ok final) :
    WpkhFinalVerified config decoded index descriptor key final := by
  unfold finalizeWpkh at result
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨compiled, spent, tx⟩, prepared, result⟩
  rw [bind_eq_ok] at result
  rcases result with ⟨⟨⟩, checked, result⟩
  simp only [bind, Except.bind] at result
  repeat' (split at result <;> try simp_all [throw, throwThe, MonadExceptOf.throw])
  cases result
  exact ⟨⟨compiled, spent, tx⟩, _, prepared, checkFinalizerOutput_eq_ok.mp checked,
    rfl, rfl, by assumption⟩

/-- Descriptor forms finalized with legacy signature hashing. -/
def LegacyFinalDescriptor : OutputDescriptor → Prop
  | .pk _ | .pkh _ | .multi _ _ | .sh _ => True
  | _ => False

/-- Newly finalized legacy inputs carry a verified scriptSig. An input that
was already final is preserved, as specified by `finalizeInput_spec`. -/
theorem Psbt.finalizeInput_legacy_sound {config : FinalizerConfig} {psbt result : Psbt}
    {index : Nat} {descriptor : OutputDescriptor}
    (shape : LegacyFinalDescriptor descriptor)
    (finalized : psbt.finalizeInput config index descriptor = .ok result) :
    result = psbt ∨ ∃ decoded final,
      psbt.decode = .ok decoded ∧ LegacyFinalVerified config decoded index descriptor final ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) } := by
  obtain ⟨decoded, input, decodes, found, outcome⟩ := Psbt.finalizeInput_spec finalized
  rcases outcome with ⟨_, same⟩ | ⟨final, produced, _, same⟩
  · exact .inl same
  · refine .inr ⟨decoded, final, decodes, ?_, same⟩
    obtain ⟨_, _, _, verified⟩ := finalInput_spec produced
    cases descriptor <;> simp only [LegacyFinalDescriptor] at shape
    all_goals first
      | contradiction
      | exact finalizeLegacySingle_verified verified
      | exact finalizeLegacyMulti_verified verified
      | exact finalizeLegacyFragment_verified verified

/-- Newly finalized native and nested P2WPKH inputs carry a verified
signature/key witness and the descriptor's scriptSig. -/
theorem Psbt.finalizeInput_wpkh_sound {config : FinalizerConfig} {psbt result : Psbt}
    {index : Nat} {descriptor : OutputDescriptor} {key : PubKey}
    (shape : descriptor = .wpkh key ∨ descriptor = .shWpkh key)
    (finalized : psbt.finalizeInput config index descriptor = .ok result) :
    result = psbt ∨ ∃ decoded final,
      psbt.decode = .ok decoded ∧ WpkhFinalVerified config decoded index descriptor key final ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) } := by
  obtain ⟨decoded, input, decodes, found, outcome⟩ := Psbt.finalizeInput_spec finalized
  rcases outcome with ⟨_, same⟩ | ⟨final, produced, _, same⟩
  · exact .inl same
  · refine .inr ⟨decoded, final, decodes, ?_, same⟩
    obtain ⟨_, _, _, verified⟩ := finalInput_spec produced
    rcases shape with rfl | rfl <;> exact finalizeWpkh_verified verified

open LeanMiniscript.Extraction

/-- Generated arguments, script commitments and Core verification for a
native or P2SH-wrapped witness script. -/
def WitnessV0FinalVerified (config : FinalizerConfig) (decoded : DecodedPsbt)
    (index : Nat) (input : InputFields) (descriptor : OutputDescriptor)
    (fragment : SurfaceFragment) (final : FinalInput) : Prop :=
  ∃ compiled spent tx witnessScript sane arguments,
    compileOutputDescriptor descriptor = .ok compiled ∧ decoded.spentOutput index = .ok spent ∧
    decoded.unsignedTransaction = .ok tx ∧ compiled.witnessScript = some witnessScript ∧
    spent.scriptPubKey = compiled.scriptPubKey ∧ checkSaneSurface .p2wsh fragment = .ok sane ∧
    satisfyFinal sane.checked.fragment (witnessV0Env config tx index input witnessScript spent.amount) =
      some arguments ∧ final.witness = arguments ++ [witnessScript] ∧
    final.scriptSig = (compiled.redeemScript.map pushData).getD ByteArray.empty ∧
    verifyWitnessV0Final config tx index compiled final spent.amount = .ok ()

theorem finalizeWitnessV0_verified {config decoded index input descriptor fragment final}
    (result : finalizeWitnessV0 config decoded index input descriptor fragment = .ok final) :
    WitnessV0FinalVerified config decoded index input descriptor fragment final :=
  finalizeWitnessV0_spec result

/-- A key signature verifies against the selected output and transaction. A
script witness spends a committed leaf with the context and arguments used
by the descriptor verifier. -/
def TaprootFinalVerified (config : FinalizerConfig) (decoded : DecodedPsbt) (index : Nat)
    (input : InputFields) (key : PubKey) (tree : Option DescriptorTree) (final : FinalInput) : Prop :=
  ∃ compiled tx spent, compileOutputDescriptor (.tr key tree) = .ok compiled ∧
    decoded.unsignedTransaction = .ok tx ∧ decoded.spentOutputs = .ok spent ∧
    (spent[index]?).map (·.scriptPubKey) = some compiled.scriptPubKey ∧
    final.scriptSig = ByteArray.empty ∧
    ((∃ signature, input.tapKeySig = some signature ∧
        keyPathValid config tx spent index (compiled.scriptPubKey.extract 2 34) signature = true ∧
        final.witness = [signature]) ∨
     ∃ (leafIndex : Nat) (prepared : PreparedDescriptorSatisfaction) (output root : ByteArray),
       compiled.taprootLeaves[leafIndex]? = some prepared.leaf ∧
       compiled.taprootOutputKey = some output ∧ compiled.taprootMerkleRoot = some root ∧
       verifyTaprootControlBlock output prepared.leaf.script prepared.leaf.controlBlock =
         .ok ⟨0xc0, tapleafHash prepared.leaf.script 0xc0, root⟩ ∧
       TxContext.fromTaproot {
         transaction := tx, spentOutputs := spent, inputIndex := index
         spendPath := .scriptPath prepared.leaf.script 0xc0 0xffffffff } = .ok prepared.context ∧
       satisfyFinal prepared.sane.checked.fragment
         (((input.tapscriptMaterial (tapleafHash prepared.leaf.script 0xc0)).validated
           config.oracle config.flags.script prepared.context).toEnv prepared.context) =
         some prepared.arguments ∧
       prepared.verify config.oracle config.flags compiled = .ok () ∧
       final.witness = prepared.witness)

private theorem noTree_leaves {key compiled}
    (hc : compileOutputDescriptor (.tr key none) = .ok compiled) :
    compiled.taprootLeaves = [] := by
  simp only [compileOutputDescriptor, bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  · split at hc <;> cases hc
    rfl

theorem finalizeTaproot_verified {config decoded index input key tree final}
    (result : finalizeTaproot config decoded index input (.tr key tree) = .ok final) :
    TaprootFinalVerified config decoded index input key tree final := by
  obtain ⟨compiled, tx, spent, hc, ht, hs, prevout, sig, source⟩ := finalizeTaproot_spec result
  refine ⟨compiled, tx, spent, hc, ht, hs, prevout, sig, ?_⟩
  rcases source with keyPath | ⟨i, leaf, prepared, found, success, witness⟩
  · exact .inl keyPath
  obtain ⟨_, _, preparation, verified⟩ :=
    (satisfyDescriptorTransaction_ok_iff _ _ _ _ _ _ _ _ _).mp success
  obtain ⟨selected, _, generated, context, _⟩ := prepareDescriptorSatisfaction_spec preparation
  have same := Option.some.inj (found.symm.trans selected)
  subst leaf
  cases tree with
  | none => simp [noTree_leaves hc] at found
  | some tree =>
    obtain ⟨output, root, out, merkle, commits⟩ := compileOutputDescriptor_taprootCommitments hc
    exact .inr ⟨i, prepared, output, root, selected, out, merkle,
      commits _ (List.mem_of_getElem? selected), context, generated, verified, witness⟩

/-- Verification at the selected input with the PSBT material used for its spend. -/
def DescriptorFinalVerified (config : FinalizerConfig) (decoded : DecodedPsbt) (index : Nat)
    (input : InputFields) (descriptor : OutputDescriptor) (final : FinalInput) : Prop :=
  match descriptor with
  | .raw _ | .addr _ | .shRaw _ => False
  | .multi _ _ | .pk _ | .pkh _ | .sh _ => LegacyFinalVerified config decoded index descriptor final
  | .wpkh key | .shWpkh key => WpkhFinalVerified config decoded index descriptor key final
  | .wsh f | .shWsh f => WitnessV0FinalVerified config decoded index input descriptor f final
  | .tr key tree => TaprootFinalVerified config decoded index input key tree final

theorem DecodedPsbt.finalInput_descriptor_verified {config decoded index descriptor final}
    (produced : DecodedPsbt.finalInput config decoded index descriptor = .ok final) :
    ∃ input, decoded.inputs[index]? = some input ∧
      DescriptorFinalVerified config decoded index input descriptor final := by
  obtain ⟨input, found, _, source⟩ := finalInput_spec produced
  refine ⟨input, found, ?_⟩
  cases descriptor <;> first
    | contradiction
    | exact finalizeLegacySingle_verified source
    | exact finalizeLegacyMulti_verified source
    | exact finalizeLegacyFragment_verified source
    | exact finalizeWpkh_verified source
    | exact finalizeWitnessV0_verified source
    | exact finalizeTaproot_verified source

/-- A successful call preserves an already-final input or writes verified
fields from the selected input's own material. -/
theorem Psbt.finalizeInput_sound {config : FinalizerConfig} {psbt result : Psbt}
    {index : Nat} {descriptor : OutputDescriptor}
    (done : psbt.finalizeInput config index descriptor = .ok result) :
    ∃ decoded input, psbt.decode = .ok decoded ∧ decoded.inputs[index]? = some input ∧
      ((input.isFinalized = true ∧ result = psbt) ∨ ∃ final,
        DescriptorFinalVerified config decoded index input descriptor final ∧
        result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) }) := by
  obtain ⟨decoded, input, read, found, source⟩ := Psbt.finalizeInput_spec done
  refine ⟨decoded, input, read, found, source.imp_right ?_⟩
  rintro ⟨final, produced, _, written⟩
  obtain ⟨prior, selected, verified⟩ := DecodedPsbt.finalInput_descriptor_verified produced
  cases Option.some.inj (selected.symm.trans found)
  exact ⟨final, verified, written⟩

theorem Psbt.finalizeInput_wsh_sound {config : FinalizerConfig} {psbt result : Psbt}
    {index} {descriptor : OutputDescriptor} {fragment}
    (shape : descriptor = .wsh fragment ∨ descriptor = .shWsh fragment)
    (done : psbt.finalizeInput config index descriptor = .ok result) :
    result = psbt ∨ ∃ decoded input final, psbt.decode = .ok decoded ∧
      decoded.inputs[index]? = some input ∧
      WitnessV0FinalVerified config decoded index input descriptor fragment final ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) } := by
  obtain ⟨decoded, input, read, found, ⟨_, same⟩ | ⟨final, proof, written⟩⟩ :=
    Psbt.finalizeInput_sound done
  · exact .inl same
  · rcases shape with rfl | rfl <;> exact .inr ⟨decoded, input, final, read, found, proof, written⟩

theorem Psbt.finalizeInput_tr_sound {config : FinalizerConfig} {psbt result : Psbt}
    {index key tree} (done : psbt.finalizeInput config index (.tr key tree) = .ok result) :
    result = psbt ∨ ∃ decoded input final, psbt.decode = .ok decoded ∧
      decoded.inputs[index]? = some input ∧ TaprootFinalVerified config decoded index input key tree final ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) } := by
  obtain ⟨decoded, input, read, found, ⟨_, same⟩ | ⟨final, proof, written⟩⟩ :=
    Psbt.finalizeInput_sound done
  · exact .inl same
  · exact .inr ⟨decoded, input, final, read, found, proof, written⟩

end LeanMiniscript.Psbt
