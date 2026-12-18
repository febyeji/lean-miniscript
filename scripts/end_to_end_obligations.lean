import Lean
import LeanMiniscript.Bitcoin.SighashInvariance
import LeanMiniscript.Extraction.PolicyCoreProofs
import LeanMiniscript.Extraction.TransactionVerificationProofs
import LeanMiniscript.Extraction.UtxoDependencyOrder
import LeanMiniscript.Policy.WitnessObservation
import LeanMiniscript.Psbt.FinalizeAndExtractProofs
import LeanMiniscript.Psbt.TaprootTransactionProofs
import LeanMiniscript.Psbt.WitnessObservation

/-! Check each end-to-end theorem against its specified proposition and audit
its transitive axioms. With `--list`, print each theorem's status. -/

open Lean Lean.Elab Lean.Elab.Term
open LeanMiniscript.Psbt LeanMiniscript.Bitcoin LeanMiniscript.Script
open LeanMiniscript.Miniscript LeanMiniscript.Extraction LeanMiniscript.Policy LeanMiniscript.Properties
open LeanMiniscript.Policy.WitnessObservation (witness)

/-- Check the independently stated type while elaborating the manifest.
Missing declarations remain in the list for the status report. -/
elab "contract% " n:ident " : " ty:term : term => do
  let name := n.getId
  let expected ← elabType ty
  synthesizeSyntheticMVarsNoPostponing
  let expected ← instantiateMVars expected
  if expected.hasMVar then throwErrorAt ty "unresolved metavariables in the contract for {name}"
  if let some info := (← getEnv).find? name then
    unless info matches .thmInfo _ do throwErrorAt n "{name} is not a theorem"
    unless ← Meta.isDefEq info.type expected do
      throwErrorAt n "{name} does not have the expected proposition {expected}"
  return toExpr name

private def obligations : List Name := [
  (contract% LeanMiniscript.Extraction.verifyTransactionInput_eq_core :
    ∀ (flags : CoreVerificationFlags) (tx : Transaction) (spent : Array TxOutput)
      (index : Nat) (witness : List ByteArray),
    let signing : TaprootSigHashContext := { transaction := tx, spentOutputs := spent, inputIndex := index }
    verifyTransactionInput flags tx spent index witness =
      match TxContext.fromTaproot signing .base with
      | .error reason => .error (.context reason)
      | .ok ctx => (coreVerifyScript flags ctx (transactionSignatureOracle tx index spent[index]!.amount)
          (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr signing)
          tx.inputs[index]!.scriptSig spent[index]!.scriptPubKey witness).mapError .verification),
  (contract% LeanMiniscript.Extraction.verifyTransactionInput_ok_iff :
    ∀ (flags : CoreVerificationFlags) (tx : Transaction) (spent : Array TxOutput)
      (index : Nat) (witness : List ByteArray),
    let signing : TaprootSigHashContext := { transaction := tx, spentOutputs := spent, inputIndex := index }
    verifyTransactionInput flags tx spent index witness = .ok () ↔
      ∃ ctx input prevout, TxContext.fromTaproot signing .base = .ok ctx ∧
        tx.inputs[index]? = some input ∧ spent[index]? = some prevout ∧
        coreVerifyScript flags ctx (transactionSignatureOracle tx index prevout.amount)
          (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr signing)
          input.scriptSig prevout.scriptPubKey witness = .ok ()),
  (contract% LeanMiniscript.Extraction.Utxo.step_commute :
    ∀ {u : Utxo.View} {a b : Transaction},
    Utxo.Ready u a → Utxo.Ready u b → Utxo.Independent a b →
    ∃ final, (Utxo.step u a).bind (Utxo.step · b) = some final ∧
      (Utxo.step u b).bind (Utxo.step · a) = some final),
  (contract% LeanMiniscript.Extraction.Utxo.prevouts_preserved :
    ∀ {u : Utxo.View} {a b : Transaction},
    Utxo.Ready u a → Utxo.Independent a b →
    ∃ spent, Utxo.prevouts u a = some spent ∧ Utxo.prevouts (Utxo.update u b) a = some spent ∧
      spent.toList.map some = a.inputs.toList.map (fun i => u i.previousOutput)),
  (contract% LeanMiniscript.Extraction.Utxo.verify_preserved :
    ∀ {u : Utxo.View} {a b : Transaction}, Utxo.Ready u a → Utxo.Independent a b →
    ∀ (flags : CoreVerificationFlags) (index : Fin a.inputs.size) (witness : List ByteArray),
    ∃ spent, Utxo.prevouts u a = some spent ∧ Utxo.prevouts (Utxo.update u b) a = some spent ∧
      Utxo.verifyAt u a flags index witness =
        some (verifyTransactionInput flags a spent index.val witness) ∧
      Utxo.verifyAt (Utxo.update u b) a flags index witness =
        some (verifyTransactionInput flags a spent index.val witness)),
  (contract% LeanMiniscript.Extraction.Utxo.observe_result :
    ∀ {u : Utxo.View} {r : Utxo.Request} {spent : Array TxOutput},
    Utxo.prevouts u r.tx = some spent → ∀ i : Fin r.tx.inputs.size,
    (Utxo.observe r spent).results[i.val]? = Utxo.verifyAt u r.tx r.flags i (r.witness i)),
  (contract% LeanMiniscript.Extraction.Utxo.run_cons :
    ∀ {u final : Utxo.View} {r : Utxo.Request} {rs : List Utxo.Request}
      {trace : List Utxo.Observation},
    Utxo.run u (r :: rs) = some (final, trace) ↔
      Utxo.Ready u r.tx ∧ ∃ spent tail, Utxo.prevouts u r.tx = some spent ∧
        Utxo.run (Utxo.update u r.tx) rs = some (final, tail) ∧
        trace = Utxo.observe r spent :: tail),
  (contract% LeanMiniscript.Extraction.Utxo.run_reorder :
    ∀ {u final : Utxo.View} {rs rs' : List Utxo.Request} {trace : List Utxo.Observation}
      {moves : List Nat},
    Utxo.run u rs = some (final, trace) → Utxo.reorder Utxo.Request.tx moves rs = some rs' →
    ∃ trace', Utxo.reorder (fun o : Utxo.Observation => o.request.tx) moves trace = some trace' ∧
      Utxo.run u rs' = some (final, trace')),
  (contract% LeanMiniscript.Extraction.Utxo.checkDependencyOrder_eq_some_iff :
    ∀ {rs rs' : List Utxo.Request} {order : List Nat},
    Utxo.checkDependencyOrder rs order = some rs' ↔
      Utxo.DependencyOrder (rs.map Utxo.Request.tx) order ∧ Utxo.inOrder rs order = rs'),
  (contract% LeanMiniscript.Extraction.Utxo.inOrder_map_some :
    ∀ {α : Type} {xs : List α} {order : List Nat}, (∀ i ∈ order, i < xs.length) →
    (Utxo.inOrder xs order).map some = order.map fun i => xs[i]?),
  (contract% LeanMiniscript.Extraction.Utxo.DependencyOrder.reorder_exists :
    ∀ {txs : List Transaction} {order : List Nat},
    (order.Perm (List.range txs.length) ∧
      order.Pairwise fun i j => i < j ∨ ∀ a ∈ txs[i]?, ∀ b ∈ txs[j]?, Utxo.Independent b a) →
    ∃ moves, ∀ {α : Type} (tx : α → Transaction) (xs : List α), xs.map tx = txs →
      Utxo.reorder tx moves xs = some (Utxo.inOrder xs order)),
  (contract% LeanMiniscript.Extraction.Utxo.run_dependencyOrder :
    ∀ {u final : Utxo.View} {rs : List Utxo.Request} {trace : List Utxo.Observation}
      {order : List Nat},
    Utxo.run u rs = some (final, trace) → Utxo.DependencyOrder (rs.map Utxo.Request.tx) order →
    Utxo.run u (Utxo.inOrder rs order) = some (final, Utxo.inOrder trace order)),
  (contract% LeanMiniscript.Bitcoin.Bip143.witnessV0SignatureHash_eq :
    ∀ (tx : Transaction) (index : Nat) (scriptCode : ByteArray) (amount : UInt64) (hashType : UInt32),
      witnessV0SignatureHash tx index scriptCode amount hashType =
        (Bip143.signatureMessage tx index scriptCode amount hashType).map doubleSHA256),
  (contract% LeanMiniscript.Bitcoin.Sighash.witnessV0_invariant :
    ∀ (m : Sighash.Mode) (a b : Transaction) (i j : Nat) (input : TxInput)
      (scriptCode : ByteArray) (amount : UInt64),
    Sighash.ValidOutpoints a → Sighash.ValidOutpoints b →
    a.inputs[i]? = some input → b.inputs[j]? = some input →
    a.version = b.version → a.locktime = b.locktime →
    Sighash.V0Inputs a b i j m → Sighash.Outputs a b i j m →
    ∃ d, witnessV0SignatureHash a i scriptCode amount m.byte.toUInt32 = .ok d ∧
      witnessV0SignatureHash b j scriptCode amount m.byte.toUInt32 = .ok d),
  (contract% LeanMiniscript.Bitcoin.Sighash.keyPath_invariant :
    ∀ (m : Sighash.Mode) (a b : TaprootSigHashContext),
    validateTaprootContext a = .ok () → validateTaprootContext b = .ok () →
    a.spendPath = .keyPath → b.spendPath = .keyPath → a.annex = b.annex →
    a.transaction.version = b.transaction.version → a.transaction.locktime = b.transaction.locktime →
    Sighash.KeyInputs a b m → Sighash.Outputs a.transaction b.transaction a.inputIndex b.inputIndex m →
    (taprootOutputType m.byte = 3 → a.inputIndex < a.transaction.outputs.size) →
    ∃ msg, taprootSignatureMessage a m.byte = .ok msg ∧
      taprootSignatureMessage b m.byte = .ok msg ∧
      taprootSignatureHash a m.byte = .ok (taggedHash "TapSighash" msg) ∧
      taprootSignatureHash b m.byte = .ok (taggedHash "TapSighash" msg)),
  (contract% LeanMiniscript.Bitcoin.Sighash.witnessV0_single_other_sequence :
    ∀ (tx : Transaction) (i k : Nat) (seq : UInt32) (code : ByteArray) (amount : UInt64)
      (_valid : Sighash.ValidOutpoints tx) (_hi : i < tx.inputs.size) (hk : k < tx.inputs.size),
    k ≠ i →
    let other := { tx with inputs := tx.inputs.set k { tx.inputs[k] with sequence := seq } }
    ∃ d, witnessV0SignatureHash tx i code amount 3 = .ok d ∧
      witnessV0SignatureHash other i code amount 3 = .ok d),
  (contract% LeanMiniscript.Bitcoin.Sighash.keyPath_single_message :
    ∀ (ctx : TaprootSigHashContext) (out : TxOutput),
    validateTaprootContext ctx = .ok () → ctx.spendPath = .keyPath →
    ctx.transaction.outputs[ctx.inputIndex]? = some out →
    let tx := ctx.transaction
    taprootSignatureMessage ctx 3 = .ok (SighashFields.concat ([
      ⟨#[0, 3]⟩, SighashFields.uintLE 4 tx.version.toNat, SighashFields.uintLE 4 tx.locktime.toNat,
      hashPrevouts tx, hashAmounts ctx.spentOutputs, hashScriptPubKeys ctx.spentOutputs,
      hashSequences tx, ⟨#[if ctx.annex.isSome then 1 else 0]⟩, SighashFields.uintLE 4 ctx.inputIndex] ++
      ctx.annex.toList.map (fun a => LeanHash160.SHA256.hash (serializeByteVector a)) ++
      [LeanHash160.SHA256.hash (serializeTxOutput out)]))),
  (contract% LeanMiniscript.Psbt.WitnessObservation.finalizeInput_same_witness :
    ∀ (s : WitnessObservation.Spend) (_checks : WitnessObservation.Checks s),
    (serializeByteVector s.x).size ≤ (serializeByteVector s.z).size →
    (serializeByteVector s.y).size ≤ (serializeByteVector s.z).size →
    (s.pending false).finalizeInput {} 0 s.descriptor = .ok s.published ∧
    (s.pending true).finalizeInput {} 0 s.descriptor = .ok s.published),
  (contract% LeanMiniscript.Psbt.finalizeWitnessV0_verified :
    ∀ {config decoded index input descriptor fragment final}
      (_result : finalizeWitnessV0 config decoded index input descriptor fragment = .ok final),
    ∃ compiled spent tx witnessScript sane arguments,
      compileOutputDescriptor descriptor = .ok compiled ∧ decoded.spentOutput index = .ok spent ∧
      decoded.unsignedTransaction = .ok tx ∧ compiled.witnessScript = some witnessScript ∧
      (∀ supplied, input.witnessScript = some supplied → supplied = witnessScript) ∧
      (∀ supplied, input.redeemScript = some supplied → compiled.redeemScript = some supplied) ∧
      spent.scriptPubKey = compiled.scriptPubKey ∧ checkSaneSurface .p2wsh fragment = .ok sane ∧
      satisfyFinal sane.checked.fragment (witnessV0Env config tx index input witnessScript spent.amount) =
        some arguments ∧ final.witness = arguments ++ [witnessScript] ∧
      final.scriptSig = (compiled.redeemScript.map pushData).getD ByteArray.empty ∧
      verifyWitnessV0Final config tx index compiled final spent.amount = .ok ()),
  (contract% LeanMiniscript.Psbt.finalizeTaproot_verified :
    ∀ {config decoded index input key tree final}
      (_result : finalizeTaproot config decoded index input (.tr key tree) = .ok final),
    TaprootFinalVerified config decoded index input key tree final),
  (contract% LeanMiniscript.Psbt.DecodedPsbt.finalInput_descriptor_verified :
    ∀ {config decoded index descriptor final}
      (_produced : DecodedPsbt.finalInput config decoded index descriptor = .ok final),
    ∃ input, decoded.inputs[index]? = some input ∧
      DescriptorFinalVerified config decoded index input descriptor final),
  (contract% LeanMiniscript.Psbt.Psbt.finalizeInput_sound :
    ∀ {config : FinalizerConfig} {psbt result : Psbt}
      {index : Nat} {descriptor : OutputDescriptor}
      (_done : psbt.finalizeInput config index descriptor = .ok result),
    ∃ decoded input, psbt.decode = .ok decoded ∧ decoded.inputs[index]? = some input ∧
      ((input.isFinalized = true ∧ result = psbt) ∨ ∃ final,
        DescriptorFinalVerified config decoded index input descriptor final ∧
        result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) })),
  (contract% LeanMiniscript.Psbt.Psbt.finalizeInput_wsh_sound :
    ∀ {config : FinalizerConfig} {psbt result : Psbt}
      {index} {descriptor : OutputDescriptor} {fragment}
      (_shape : descriptor = .wsh fragment ∨ descriptor = .shWsh fragment)
      (_done : psbt.finalizeInput config index descriptor = .ok result),
    result = psbt ∨ ∃ decoded input final, psbt.decode = .ok decoded ∧
      decoded.inputs[index]? = some input ∧
      WitnessV0FinalVerified config decoded index input descriptor fragment final ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) }),
  (contract% LeanMiniscript.Psbt.Psbt.finalizeInput_tr_sound :
    ∀ {config : FinalizerConfig} {psbt result : Psbt}
      {index key tree} (_done : psbt.finalizeInput config index (.tr key tree) = .ok result),
    result = psbt ∨ ∃ decoded input final, psbt.decode = .ok decoded ∧
      decoded.inputs[index]? = some input ∧ TaprootFinalVerified config decoded index input key tree final ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) }),
  (contract% LeanMiniscript.Psbt.Psbt.finalizeAndExtract_verified :
    ∀ {config : FinalizerConfig} {psbt : Psbt}
      {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray}
      (_completed : psbt.finalizeAndExtract config descriptors = .ok bytes),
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
           DescriptorFinalVerified config decoded index prior descriptor ⟨spent.scriptSig, witness⟩)),
  (contract% LeanMiniscript.Psbt.Psbt.finalize_map_source_context :
    ∀ {config : FinalizerConfig} {psbt result : Psbt}
    {descriptors : List (Option OutputDescriptor)} {after : DecodedPsbt} {index : Nat} {map : KeyValueMap}
    (_finalized : psbt.finalize config descriptors = .ok result) (_written : result.decode = .ok after)
    (_found : result.inputs[index]? = some map),
    psbt.inputs[index]? = some map ∨
      ∃ (d : OutputDescriptor) (source : Psbt) (before : DecodedPsbt) (prior : KeyValueMap) (final : FinalInput),
        descriptors[index]? = some (some d) ∧ source.decode = .ok before ∧ before.SameContext after ∧
        before.finalInput config index d = .ok final ∧ map = finalizedInputMap prior final),
  (contract% LeanMiniscript.Psbt.Psbt.finalizeAndExtract_verified_context :
    ∀ {config : FinalizerConfig} {psbt : Psbt}
    {descriptors : List (Option OutputDescriptor)} {bytes : ByteArray}
    (_completed : psbt.finalizeAndExtract config descriptors = .ok bytes),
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
           DescriptorFinalVerified config decoded index prior descriptor ⟨spent.scriptSig, witness⟩)),
  (contract% LeanMiniscript.Extraction.verifyNativeTaprootTransaction_keyPath_iff :
    ∀ (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
      (spent : Array TxOutput) (index : Nat) (output signature : ByteArray) (annex : Option ByteArray)
      {ctx : TxContext}
      (_context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
        .ok ctx)
      (_size : output.size = 32) (_truth : castToBool output = true)
      (_enabled : flags.witness = true) (_taproot : flags.taproot = true)
      (_tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50),
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) ([signature] ++ annex.toList) = .ok () ↔
    checkSchnorrSignatureEncoding signature = .ok () ∧
      ∃ digest, taprootSignatureHash { transaction := tx, spentOutputs := spent, inputIndex := index, annex }
          (if signature.size == 65 then signature[64]! else 0) = .ok digest ∧
        oracle.checkSchnorrSig (signature.extract 0 64) output digest = true),
  (contract% LeanMiniscript.Extraction.verifyNativeTaprootTransaction_scriptPath_iff :
    ∀ (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
      (spent : Array TxOutput) (index : Nat) (output script control root : ByteArray)
      (arguments : List ByteArray) {ctx : TxContext}
      (_context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
        .ok ctx)
      (_truth : castToBool output = true) (_enabled : flags.witness = true)
      (_taproot : flags.taproot = true)
      (_commitment : verifyTaprootControlBlock output script control =
        .ok ⟨0xc0, tapleafHash script 0xc0, root⟩),
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) (arguments ++ [script, control]) = .ok () ↔
    executeCoreWitnessScript (executeCoreScript flags ctx (fun _ _ => oracle)) flags
      (coreTaprootRequest arguments script control) = .ok ()),
  (contract% LeanMiniscript.Extraction.verifyNativeTaprootTransaction_serialized_scriptPath :
    ∀ (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
      (spent : Array TxOutput) (index : Nat) (internalKey output script : ByteArray)
      (path : List ByteArray) (point : Nat × Nat) (arguments : List ByteArray) {ctx : TxContext}
      (_context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
        .ok ctx)
      (_truth : castToBool output = true) (_enabled : flags.witness = true) (_taproot : flags.taproot = true)
      (_depth : path.length ≤ 128) (_sizes : ∀ hash ∈ path, hash.size = 32)
      (_width : output.size = 32) (_outputX : Secp256k1.decodeBE output = point.1)
      (_tweaked : taprootTweakPoint internalKey
        (taggedHash "TapTweak" (internalKey ++ path.foldl tapbranchHash (tapleafHash script 0xc0))) =
        .ok point),
    let control := path.foldl (· ++ ·)
      (ByteArray.mk #[if point.2 % 2 == 1 then 0xc1 else 0xc0] ++ internalKey)
    executeCoreWitnessScript (executeCoreScript flags ctx (fun _ _ => oracle)) flags
      (coreTaprootRequest arguments script control) = .ok () →
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) (arguments ++ [script, control]) = .ok ()),
  (contract% LeanMiniscript.Psbt.TaprootFinalVerified.verifyNative :
    ∀ {config decoded index input key tree final tx spent compiled ctx}
      (_verified : TaprootFinalVerified config decoded index input key tree final)
      (_compiledEq : compileOutputDescriptor (.tr key tree) = .ok compiled)
      (_transaction : decoded.unsignedTransaction = .ok tx) (_prevouts : decoded.spentOutputs = .ok spent)
      (_context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
        .ok ctx)
      (_enabled : config.flags.witness = true) (_taproot : config.flags.taproot = true)
      (_truth : castToBool (compiled.scriptPubKey.extract 2 34) = true),
    verifyNativeTaprootTransaction config.oracle config.flags tx spent index final.scriptSig
      compiled.scriptPubKey final.witness = .ok ()),
  (contract% LeanMiniscript.Psbt.Psbt.finalizeInput_tr_native_sound :
    ∀ {config : FinalizerConfig} {psbt result : Psbt}
      {index key tree} (_done : psbt.finalizeInput config index (.tr key tree) = .ok result)
      (_enabled : config.flags.witness = true) (_taproot : config.flags.taproot = true),
    result = psbt ∨ ∃ decoded final, psbt.decode = .ok decoded ∧
      result = { psbt with inputs := psbt.inputs.modify index (finalizedInputMap · final) } ∧
      ∀ compiled tx spent ctx, compileOutputDescriptor (.tr key tree) = .ok compiled →
        decoded.unsignedTransaction = .ok tx → decoded.spentOutputs = .ok spent →
        TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } = .ok ctx →
        castToBool (compiled.scriptPubKey.extract 2 34) = true →
        verifyNativeTaprootTransaction config.oracle config.flags tx spent index final.scriptSig
          compiled.scriptPubKey final.witness = .ok ()),
  (contract% LeanMiniscript.Miniscript.SaneFragment.satisfyFinal_of_possible :
    ∀ {ctx} (sane : SaneFragment ctx) (env : SatEnv)
      (_possible : (satisfactionCandidates sane.checked.fragment env).sat.Possible),
    ∃ witness, satisfyFinal sane.checked.fragment env = some witness),
  (contract% LeanMiniscript.Policy.WitnessObservation.twoKey_wire_iff :
    ∀ {a b : PubKey} {x y bytes : ByteArray} {p q : Nat} {sane : SaneFragment .p2wsh}
      {before after : SatEnv},
    compilePolicy .p2wsh (.or p (.key a) q (.key b)) = .ok sane →
    sane.checked.fragment = .or_b (.c (.pk_k a)) (.s (.c (.pk_k b))) →
    serializeScript (compileConcrete sane.checked.fragment) = .ok bytes →
    before.signatureFor a = some x → before.signatureFor b = none →
    after.signatureFor a = some x → after.signatureFor b = some y →
    ∃ u v, witness (.or p (.key a) q (.key b)) before = some u ∧
      witness (.or p (.key a) q (.key b)) after = some v ∧
      (serializeWitness u = serializeWitness v ↔
        (serializeByteVector x).size ≤ (serializeByteVector y).size)),
  (contract% LeanMiniscript.Policy.WitnessObservation.twoKey_verified :
    ∀ {a b : PubKey} {x y bytes : ByteArray} {p q : Nat} {sane : SaneFragment .p2wsh}
      {before after : SatEnv} [PrimitiveModel],
    compilePolicy .p2wsh (.or p (.key a) q (.key b)) = .ok sane →
    sane.checked.fragment = .or_b (.c (.pk_k a)) (.s (.c (.pk_k b))) →
    serializeScript (compileConcrete sane.checked.fragment) = .ok bytes →
    before.signatureFor a = some x → before.signatureFor b = none →
    after.signatureFor a = some x → after.signatureFor b = some y →
    (serializeByteVector x).size ≤ (serializeByteVector y).size →
    ∀ {scriptPubKey flags ctx oracles} (keyPath : CoreKeyPathChecker),
    CompiledScriptSpend .p2wsh bytes scriptPubKey [bytes] →
    CompiledScriptRun .p2wsh before flags ctx oracles bytes →
    ∃ w, witness (.or p (.key a) q (.key b)) before = some w ∧
      witness (.or p (.key a) q (.key b)) after = some w ∧
      coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey w = .ok ()),
  (contract% LeanMiniscript.Extraction.compilePolicyChecked_core_satisfy_sound :
    ∀ {context policy} {sane : SaneFragment context}
      (_compiled : compilePolicyChecked context policy = some sane.checked)
      (bytes scriptPubKey : ByteArray) (suffix : List ByteArray) (env : SatEnv)
      (flags : CoreVerificationFlags) (ctx : TxContext)
      (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker),
    CompiledScriptBytes sane.checked.fragment bytes →
      CompiledScriptSpend context bytes scriptPubKey suffix →
      CompiledScriptRun context env flags ctx oracles bytes →
      (policy.eval env.material = true ↔ ∃ arguments,
        satisfyFinal sane.checked.fragment env = some arguments ∧ arguments.ItemsBounded ∧
        WithinResourceLimits context sane.checked.fragment ∧
        coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey (arguments ++ suffix) = .ok ())),
  (contract% LeanMiniscript.Extraction.compilePolicy_core_satisfy_sound :
    ∀ {context policy} {sane : SaneFragment context}
      (_compiled : compilePolicy context policy = .ok sane)
      (bytes scriptPubKey : ByteArray) (suffix : List ByteArray) (env : SatEnv)
      (flags : CoreVerificationFlags) (ctx : TxContext)
      (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker),
    CompiledScriptBytes sane.checked.fragment bytes →
      CompiledScriptSpend context bytes scriptPubKey suffix →
      CompiledScriptRun context env flags ctx oracles bytes →
      (policy.eval env.material = true ↔ ∃ arguments,
        satisfyFinal sane.checked.fragment env = some arguments ∧ arguments.ItemsBounded ∧
        WithinResourceLimits context sane.checked.fragment ∧
        coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey (arguments ++ suffix) = .ok ())),
  (contract% LeanMiniscript.Extraction.compilePolicyChecked_core_nonMalleable :
    ∀ {context policy} {sane : SaneFragment context}
      (_compiled : compilePolicyChecked context policy = some sane.checked)
      {bytes scriptPubKey suffix env flags ctx oracles keyPath arguments other}
      (_serialized : CompiledScriptBytes sane.checked.fragment bytes)
      (_spend : CompiledScriptSpend context bytes scriptPubKey suffix)
      (_run : CompiledScriptRun context env flags ctx oracles bytes)
      (_generated : satisfyFinal sane.checked.fragment env = some arguments)
      (_thirdParty : ThirdPartyWitness sane.checked.fragment env.txCtx arguments other)
      (_recover : LocalHashSlotRecovery sane.checked.fragment env arguments)
      (_disjoint : context = .p2wsh →
        LocalPreimageSignatureDisjoint sane.checked.fragment env flags.script arguments)
      (_accepted : coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey
        (other ++ suffix) = .ok ()),
    policy.eval env.material = true ∧ other = arguments ∧
      CanonicalSatisfaction sane.checked.fragment env other),
  (contract% LeanMiniscript.Extraction.compilePolicyChecked_core_dissatisfy_sound :
    ∀ {context policy} {sane : SaneFragment context}
      (_compiled : compilePolicyChecked context policy = some sane.checked)
      {bytes scriptPubKey suffix env flags ctx oracles keyPath arguments}
      (_serialized : CompiledScriptBytes sane.checked.fragment bytes)
      (_spend : CompiledScriptSpend context bytes scriptPubKey suffix)
      (_run : CompiledScriptRun context env flags ctx oracles bytes)
      (_dissatisfiable : ValidDissatisfiableMiniscript context sane.checked.fragment)
      (_generated : dissatisfy sane.checked.fragment env = some arguments),
    coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey
      (arguments ++ suffix) = .error (.script .evalFalse))
]

private def status (name : Name) : CoreM String := do
  unless (← getEnv).contains name do return "missing"
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := (← collectAxioms name).filter (!standard.contains ·)
  if unexpected.isEmpty then return "proved"
  return s!"unexpected axioms {unexpected}"

def main (args : List String) : IO UInt32 := do
  unless obligations.Nodup do throw <| IO.userError "duplicate end-to-end obligation"
  initSearchPath (← findSysroot)
  let env ← importModules #[
    { module := `LeanMiniscript.Bitcoin.SighashInvariance },
    { module := `LeanMiniscript.Extraction.TransactionVerificationProofs },
    { module := `LeanMiniscript.Extraction.UtxoDependencyOrder },
    { module := `LeanMiniscript.Extraction.PolicyCoreProofs },
    { module := `LeanMiniscript.Policy.WitnessObservation },
    { module := `LeanMiniscript.Psbt.FinalizeAndExtractProofs },
    { module := `LeanMiniscript.Psbt.TaprootTransactionProofs },
    { module := `LeanMiniscript.Psbt.WitnessObservation }] {}
  let (statuses, _) ← (obligations.mapM status).toIO
    { fileName := "end_to_end_obligations", fileMap := default } { env }
  for (name, result) in obligations.zip statuses do
    if args.contains "--list" || result != "proved" then IO.println s!"{result} {name}"
  let unproved := (statuses.filter (· != "proved")).length
  IO.println unproved
  return if unproved == 0 then 0 else 1
