import LeanMiniscript.Psbt.FinalizationTraceProofs
import LeanMiniscript.Psbt.FinalizationContextProofs

namespace LeanMiniscript.Psbt

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript

/-- An extracted input either retains the caller's final fields, or is the
exact result of a verified finalizer in its recorded transaction context. -/
def ExtractedInputSource (config : FinalizerConfig) (original : Psbt)
    (version index : Nat) (final : FinalInput) : Prop :=
  (∃ map input, original.inputs[index]? = some map ∧
    decodeInput version map = .ok input ∧ input.isFinalized = true ∧ input.finalInput = final) ∨
  ∃ (stage : Psbt) (decoded : DecodedPsbt) (descriptor : OutputDescriptor), stage.decode = .ok decoded ∧
    decoded.finalInput config index descriptor = .ok final ∧
    FinalInputVerified config decoded index descriptor final

private theorem source_of_map {config : FinalizerConfig} {original : Psbt}
    {version index : Nat} {map : KeyValueMap} {input : InputFields}
    (source : FinalizedMapSource config original index map)
    (read : decodeInput version map = .ok input) (ready : input.isFinalized = true) :
    ExtractedInputSource config original version index input.finalInput := by
  rcases source with preserved | ⟨stage, decoded, descriptor, prior, final,
      decodedEq, _, produced, verified, rfl⟩
  · exact .inl ⟨map, input, preserved, read, ready, rfl⟩
  · obtain ⟨count, items⟩ := DecodedPsbt.finalInput_witnessFits produced
    have fields := decodeInput_finalizedInputMap_finals count items read
    rw [fields]
    exact .inr ⟨stage, decoded, descriptor, decodedEq, produced, verified⟩

/-- Whole-PSBT finalization and extraction: every returned input retains its
source, both final fields reach the transaction, and the returned bytes are
its network serialization. Generated witnesses pass the uint64 length check.
Preserved inputs remain explicit because finalization does not reverify them. -/
theorem Psbt.finalizeAndExtract_spec {config : FinalizerConfig} {psbt : Psbt}
    {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray}
    (completed : psbt.finalizeAndExtract config descriptors = .ok bytes) :
    ∃ result decoded tx unsigned,
      psbt.finalize config descriptors = .ok result ∧
      result.decode = .ok decoded ∧ decoded.finalTransaction = .ok tx ∧
      decoded.unsignedTransaction = .ok unsigned ∧
      bytes = serializeWitnessTransaction tx.transaction tx.witnesses ∧
      tx.transaction.version = unsigned.version ∧
      tx.transaction.outputs = unsigned.outputs ∧
      tx.transaction.locktime = unsigned.locktime ∧
      tx.transaction.inputs.size = psbt.inputs.length ∧
      tx.witnesses.length = psbt.inputs.length ∧
      ∀ index, index < psbt.inputs.length → ∃ (input : InputFields) (original : TxInput),
        decoded.inputs[index]? = some input ∧ input.isFinalized = true ∧
        unsigned.inputs[index]? = some original ∧
        tx.transaction.inputs[index]? = some { original with scriptSig := input.finalInput.scriptSig } ∧
        tx.witnesses[index]? = some input.finalInput.witness ∧
        ExtractedInputSource config psbt decoded.global.psbtVersion index input.finalInput := by
  unfold Psbt.finalizeAndExtract at completed
  cases hf : psbt.finalize config descriptors with
  | error error => simp [hf, bind, Except.bind] at completed
  | ok result =>
    simp only [hf, bind, Except.bind] at completed
    have extracted : result.extract = .ok bytes := by
      cases h : result.extract <;> simp_all [Except.mapError]
    obtain ⟨decoded, tx, read, extractedTx, serialized⟩ := Psbt.extract_spec extracted
    obtain ⟨_, _, length, sources⟩ := Psbt.finalize_sources hf
    have inputLength := (Psbt.decode_shape read).2.2
    obtain ⟨unsigned, unsignedEq, version, outputs, locktime, count, witnesses, fields⟩ :=
      DecodedPsbt.finalTransaction_spec (fun _ h => Psbt.unsignedTransaction_inputCount read h) extractedTx
    refine ⟨result, decoded, tx, unsigned, rfl, read, extractedTx, unsignedEq, serialized,
      version, outputs, locktime, count.trans (inputLength.trans length),
      witnesses.trans (inputLength.trans length), ?_⟩
    intro index range
    have decodedRange : index < decoded.inputs.length := by omega
    have mapRange : index < result.inputs.length := by omega
    have found := List.getElem?_eq_getElem decodedRange
    obtain ⟨ready, ⟨original, originalEq, scriptSig⟩, witness⟩ := fields index _ found
    have selected := List.getElem?_eq_getElem mapRange
    obtain ⟨input, typed, inputRead⟩ := Psbt.decode_input read selected
    have same : input = decoded.inputs[index] := Option.some.inj (typed.symm.trans found)
    subst input
    exact ⟨decoded.inputs[index], original, found, ready, originalEq, scriptSig, witness,
      source_of_map (sources index _ selected) inputRead ready⟩

/-- Finalization and extraction preserve the original transaction and UTXO context. -/
theorem Psbt.finalizeAndExtract_context {config : FinalizerConfig} {psbt : Psbt}
    {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray} {before : DecodedPsbt}
    (read : psbt.decode = .ok before)
    (completed : psbt.finalizeAndExtract config descriptors = .ok bytes) :
    ∃ result after tx,
      psbt.finalize config descriptors = .ok result ∧ result.decode = .ok after ∧
      after.finalTransaction = .ok tx ∧
      bytes = serializeWitnessTransaction tx.transaction tx.witnesses ∧
      before.unsignedTransaction = after.unsignedTransaction ∧
      before.spentOutputs = after.spentOutputs := by
  obtain ⟨result, after, tx, _, finalized, written, extracted, _, serialized, _⟩ :=
    Psbt.finalizeAndExtract_spec completed
  obtain ⟨transaction, spent⟩ := Psbt.finalize_preserves_transaction read written finalized
  exact ⟨result, after, tx, finalized, written, extracted, serialized, transaction, spent⟩

/-- A caller's input property lifts through the whole pipeline when it holds
for retained final fields and follows from each generated input's verifier
evidence. This states the obligation for already-finalized/skipped inputs.
The evidence records each finalization context; identifying those contexts
with an external consensus verifier remains a separate contract. -/
theorem Psbt.finalizeAndExtract_preserves {config : FinalizerConfig} {psbt : Psbt}
    {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray}
    (P : Nat → FinalInput → Prop)
    (existing : ∀ version index map input, psbt.inputs[index]? = some map →
      decodeInput version map = .ok input → input.isFinalized = true → P index input.finalInput)
    (generated : ∀ decoded index descriptor final,
      FinalInputVerified config decoded index descriptor final → P index final)
    (completed : psbt.finalizeAndExtract config descriptors = .ok bytes) :
    ∃ tx : WitnessTransaction,
      bytes = serializeWitnessTransaction tx.transaction tx.witnesses ∧
      tx.transaction.inputs.size = psbt.inputs.length ∧
      tx.witnesses.length = psbt.inputs.length ∧
      ∀ index, index < psbt.inputs.length → ∃ (input : TxInput) (witness : List ByteArray),
        tx.transaction.inputs[index]? = some input ∧ tx.witnesses[index]? = some witness ∧
        P index ⟨input.scriptSig, witness⟩ := by
  obtain ⟨_, decoded, tx, _, _, _, _, _, serialized, _, _, _, count, witnesses, fields⟩ :=
    Psbt.finalizeAndExtract_spec completed
  refine ⟨tx, serialized, count, witnesses, ?_⟩
  intro index range
  obtain ⟨input, original, _, _, _, scriptSig, witness, source⟩ := fields index range
  have valid : P index input.finalInput := by
    rcases source with ⟨map, prior, found, read, ready, same⟩ |
      ⟨_, stage, descriptor, _, produced, verified⟩
    · rw [← same]; exact existing decoded.global.psbtVersion index map prior found read ready
    · exact generated stage index descriptor input.finalInput verified
  exact ⟨{ original with scriptSig := input.finalInput.scriptSig }, input.finalInput.witness,
    scriptSig, witness, valid⟩

/-- For each newly finalized input, the extracted transaction carries the witness
verified for its scheduled descriptor, with the same unsigned transaction and UTXOs. -/
theorem Psbt.finalizeAndExtract_verified_context {config : FinalizerConfig} {psbt : Psbt}
    {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray}
    (completed : psbt.finalizeAndExtract config descriptors = .ok bytes) :
    ∃ (result : Psbt) (after : DecodedPsbt) (tx : WitnessTransaction),
      psbt.finalize config descriptors = .ok result ∧ result.decode = .ok after ∧
      after.finalTransaction = .ok tx ∧ bytes = serializeWitnessTransaction tx.transaction tx.witnesses ∧
      tx.transaction.inputs.size = psbt.inputs.length ∧ tx.witnesses.length = psbt.inputs.length ∧
      ∀ index, index < psbt.inputs.length → ∃ (spent : TxInput) (witness : List ByteArray),
        tx.transaction.inputs[index]? = some spent ∧ tx.witnesses[index]? = some witness ∧
        ((∃ map prior, psbt.inputs[index]? = some map ∧ decodeInput after.global.psbtVersion map = .ok prior ∧
            prior.isFinalized = true ∧ prior.finalInput = ⟨spent.scriptSig, witness⟩) ∨
         ∃ (stage : Psbt) (decoded : DecodedPsbt) (prior : InputFields) (descriptor : OutputDescriptor),
           descriptors[index]? = some (some descriptor) ∧ stage.decode = .ok decoded ∧
           decoded.SameContext after ∧ decoded.inputs[index]? = some prior ∧
           DescriptorFinalVerified config decoded index prior descriptor ⟨spent.scriptSig, witness⟩) := by
  obtain ⟨result, after, tx, _, finalized, written, extracted, _, serialized, _, _, _, count, length, fields⟩ :=
    Psbt.finalizeAndExtract_spec completed
  refine ⟨result, after, tx, finalized, written, extracted, serialized, count, length, ?_⟩
  intro index range
  obtain ⟨input, original, inputFound, ready, _, scriptSig, witness, _⟩ := fields index range
  refine ⟨_, _, scriptSig, witness, ?_⟩
  have mapRange : index < result.inputs.length := (Psbt.finalize_sources finalized).2.2.1 ▸ range
  have selected := List.getElem?_eq_getElem mapRange
  obtain ⟨other, atIndex, readMap⟩ := Psbt.decode_input written selected
  have same : other = input := Option.some.inj (atIndex.symm.trans inputFound)
  subst other
  rcases Psbt.finalize_map_source_context finalized written selected with preserved |
    ⟨descriptor, stage, decoded, prior, final, scheduled, readStage, context, produced, mapEq⟩
  · exact .inl ⟨_, input, preserved, readMap, ready, rfl⟩
  · rw [mapEq] at readMap
    obtain ⟨items, sizes⟩ := DecodedPsbt.finalInput_witnessFits produced
    have finalEq := decodeInput_finalizedInputMap_finals items sizes readMap
    obtain ⟨priorInput, atStage, verified⟩ := DecodedPsbt.finalInput_descriptor_verified produced
    refine .inr ⟨stage, decoded, priorInput, descriptor, scheduled, readStage, context, atStage, ?_⟩
    change DescriptorFinalVerified config decoded index priorInput descriptor input.finalInput
    rwa [finalEq]

/-- The serialized transaction contains the caller's pre-finalized fields or
the exact scriptSig and witness verified for the descriptor at that input. -/
theorem Psbt.finalizeAndExtract_verified {config : FinalizerConfig} {psbt : Psbt}
    {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray}
    (completed : psbt.finalizeAndExtract config descriptors = .ok bytes) :
    ∃ (tx : WitnessTransaction) (version : Nat),
      bytes = serializeWitnessTransaction tx.transaction tx.witnesses ∧
      tx.transaction.inputs.size = psbt.inputs.length ∧ tx.witnesses.length = psbt.inputs.length ∧
      ∀ index, index < psbt.inputs.length → ∃ (spent : TxInput) (witness : List ByteArray),
        tx.transaction.inputs[index]? = some spent ∧ tx.witnesses[index]? = some witness ∧
        ((∃ map prior, psbt.inputs[index]? = some map ∧ decodeInput version map = .ok prior ∧
            prior.isFinalized = true ∧ prior.finalInput = ⟨spent.scriptSig, witness⟩) ∨
         ∃ (stage : Psbt) (decoded : DecodedPsbt) (prior : InputFields) (descriptor : OutputDescriptor),
           stage.decode = .ok decoded ∧
           decoded.inputs[index]? = some prior ∧
           DescriptorFinalVerified config decoded index prior descriptor ⟨spent.scriptSig, witness⟩) := by
  obtain ⟨_, after, tx, _, _, _, bytesEq, count, length, fields⟩ := Psbt.finalizeAndExtract_verified_context completed
  refine ⟨tx, after.global.psbtVersion, bytesEq, count, length, ?_⟩
  intro index range
  obtain ⟨spent, witness, spentEq, witnessEq, source⟩ := fields index range
  refine ⟨spent, witness, spentEq, witnessEq, ?_⟩
  rcases source with retained | ⟨stage, decoded, prior, descriptor, _, read, _, found, verified⟩
  · exact .inl retained
  · exact .inr ⟨stage, decoded, prior, descriptor, read, found, verified⟩

end LeanMiniscript.Psbt
