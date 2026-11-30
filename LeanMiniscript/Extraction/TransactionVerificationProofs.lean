import LeanMiniscript.Bitcoin.Bip143Proofs
import LeanMiniscript.Bitcoin.Bip341Proofs
import LeanMiniscript.Bitcoin.TaprootControlBlockProofs
import LeanMiniscript.Extraction.CoreFixtureExecution
import LeanMiniscript.Extraction.ScriptEquivalenceProofs
import LeanMiniscript.Extraction.TransactionVerification

namespace LeanMiniscript.Extraction

open LeanMiniscript.Bitcoin LeanMiniscript.Script

/-- A transaction-backed Tapscript signature opcode hashes the BIP341/342
fields with its witness annex, leaf and last executed separator position. -/
theorem signatureHashFor_tapscript_message (ctx : TxContext) (base : TaprootSigHashContext)
    (request : CoreScriptExecutionRequest) (position : UInt32) (signature : ByteArray)
    (transaction : ctx.taproot = some base) (version : request.sigVersion = .tapscript) :
    let signing := { base with
      annex := request.annex
      spendPath := .scriptPath request.scriptBytes request.leafVersion position }
    signatureHashFor (withCodeSeparatorPosition (typedScriptContext ctx request) position) signature =
      ((Bip341.signatureMessage signing (if signature.size = 65 then signature[64]! else 0)).map
        (taggedHash "TapSighash")).mapError (fun _ => ScriptError.schnorrSigHashType) := by
  dsimp only
  simp only [typedScriptContext, withCodeSeparatorPosition, version, transaction,
    show (SignatureVersion.tapscript == .tapscript) = true by rfl, ↓reduceIte,
    Option.map_some, signatureHashFor, Bip341.taprootSignatureHash_eq]
  cases Bip341.signatureMessage { base with
          annex := request.annex
          spendPath := .scriptPath request.scriptBytes request.leafVersion position }
      (if signature.size = 65 then signature[64]! else 0) <;> rfl

/-- An accepted witness-v0 signature checks against the BIP143 message
selected by its own final byte and the spent output's amount. -/
theorem transactionSignatureOracle_witnessV0_iff (tx : Transaction) (index : Nat) (amount : UInt64)
    (scriptCode signature key suppliedHash : ByteArray) :
    (transactionSignatureOracle tx index amount .witnessV0 scriptCode).checkSig
      signature key suppliedHash = true ↔
      signature.size ≠ 0 ∧ ∃ message,
        Bip143.signatureMessage tx index scriptCode amount
          (UInt32.ofNat signature[signature.size - 1]!.toNat) = .ok message ∧
        ECDSA.verify (signature.extract 0 (signature.size - 1)) key (doubleSHA256 message) = true := by
  unfold transactionSignatureOracle CryptoOracle.pureLeanHashes
  simp only [show (SignatureVersion.witnessV0 == .witnessV0) = true by rfl,
    ↓reduceIte, Bip143.witnessV0SignatureHash_eq]
  by_cases empty : signature.size = 0
  · simp [empty]
  · cases Bip143.signatureMessage tx index scriptCode amount
          (UInt32.ofNat signature[signature.size - 1]!.toNat) <;> simp [empty, Except.map]

/-- Typed verification yields the modeled Core verdict for the indexed
scriptSig and prevout, including exact setup and verification errors.
All hash and signature checkers here are concrete Lean functions. -/
theorem verifyTransactionInput_eq_core (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (witness : List ByteArray) :
    let signing : TaprootSigHashContext := { transaction := tx, spentOutputs := spent, inputIndex := index }
    verifyTransactionInput flags tx spent index witness =
      match TxContext.fromTaproot signing .base with
      | .error reason => .error (.context reason)
      | .ok ctx =>
        (coreVerifyScript flags ctx (transactionSignatureOracle tx index spent[index]!.amount)
          (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr signing)
          tx.inputs[index]!.scriptSig spent[index]!.scriptPubKey witness).mapError .verification := by
  dsimp only [verifyTransactionInput]
  cases TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } .base <;>
    simp only [Except.mapError, bind, Except.bind, coreVerifyScript_eq_typedVerifyScript]

/-- Successful verification identifies the actual input and spent output
used by Core at the same index. Its scriptCode callbacks use that output's
amount and its key-path checker uses the same transaction and prevout set. -/
theorem verifyTransactionInput_ok_iff (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (witness : List ByteArray) :
    let signing : TaprootSigHashContext := { transaction := tx, spentOutputs := spent, inputIndex := index }
    verifyTransactionInput flags tx spent index witness = .ok () ↔
      ∃ ctx input prevout, TxContext.fromTaproot signing .base = .ok ctx ∧
        tx.inputs[index]? = some input ∧ spent[index]? = some prevout ∧
        coreVerifyScript flags ctx (transactionSignatureOracle tx index prevout.amount)
          (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr signing)
          input.scriptSig prevout.scriptPubKey witness = .ok () := by
  dsimp only
  rw [verifyTransactionInput_eq_core]
  cases prepared : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index }
      .base with
  | error e => simp
  | ok ctx =>
    have range : ¬(index ≥ tx.inputs.size ∨ index > 4294967295) := by
      rintro (bad | bad) <;>
        simp [TxContext.fromTaproot, validateTaprootContext, bad, bind, Except.bind] at prepared
    have aligned : spent.size = tx.inputs.size := by
      apply Classical.byContradiction
      intro bad
      simp [TxContext.fromTaproot, validateTaprootContext, range, bad, bind, Except.bind] at prepared
    have hi : index < tx.inputs.size := by omega
    have hs : index < spent.size := by omega
    simp only [hi, hs, getElem!_pos, Array.getElem?_eq_getElem, Except.ok.injEq, Option.some.injEq,
      exists_and_left]
    cases result : coreVerifyScript flags ctx (transactionSignatureOracle tx index spent[index].amount)
      (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr
        { transaction := tx, spentOutputs := spent, inputIndex := index })
      tx.inputs[index].scriptSig spent[index].scriptPubKey witness <;> simp [Except.mapError, result]

/-- Core's credit/spend fixture construction supplies exactly the fields
used by the general typed input verifier, for arbitrary scripts and witnesses. -/
theorem verifyTransactionInput_coreFixture (flags : CoreVerificationFlags)
    (sig pub : ByteArray) (amount : UInt64) (witness : List ByteArray) :
    let fixture := coreFixtureTransaction sig pub amount
    verifyTransactionInput flags fixture.spend fixture.spentOutputs fixture.inputIndex witness =
      (verifyScriptWith (executeCoreFixtureScript fixture flags) flags (checkCoreFixtureKeyPath fixture)
        sig pub witness).mapError .verification := by
  let fixture := coreFixtureTransaction sig pub amount
  let signing : TaprootSigHashContext :=
    { transaction := fixture.spend, spentOutputs := fixture.spentOutputs, inputIndex := fixture.inputIndex }
  have widths : fixture.spend.inputs.any (fun i => i.previousOutput.txid.size != 32) = false := by
    rw [← Array.any_toList]
    change ((doubleSHA256 (serializeTransaction fixture.credit)).size != 32 || false) = false
    simp [doubleSHA256, sha256_size]
  have valid : validateTaprootContext signing = .ok () := by
    change (if fixture.spend.inputs.any (fun i => i.previousOutput.txid.size != 32) then
      Except.error SighashError.outpointHashSize else Except.ok ()) = Except.ok ()
    rw [widths]
    rfl
  dsimp only
  rw [verifyTransactionInput_eq_core]
  dsimp only [signing, fixture] at valid
  simp only [TxContext.fromTaproot, valid, bind, Except.bind, pure, Except.pure]
  rfl

end LeanMiniscript.Extraction
