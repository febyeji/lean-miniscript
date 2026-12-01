import LeanMiniscript.Bitcoin.Secp256k1SubgroupProofs
import LeanMiniscript.Extraction.Bip340TransactionProofs
import LeanMiniscript.Extraction.EcdsaTransactionProofs

namespace LeanMiniscript.Extraction.GroupSignature
open Bitcoin Script Secp256k1.Group

def TaprootSigns (ctx : TaprootSigHashContext) (sig key : ByteArray) : Prop :=
  Bip340Transaction.WireEncoding sig ∧ ∃ bytes,
    Bip341.signatureMessage ctx (if sig.size == 65 then sig[64]! else 0) = .ok bytes ∧
    SchnorrAccepts (sig.extract 0 64) key (taggedHash "TapSighash" bytes)

private theorem signs_iff (ctx : TaprootSigHashContext) (sig key : ByteArray) :
    Bip340Transaction.Signs ctx sig key ↔ TaprootSigns ctx sig key := by
  simp only [Bip340Transaction.Signs, TaprootSigns, ← Bip340.verify_iff, schnorr_sub_iff]

theorem keyPath_iff (base : TaprootSigHashContext) (sig key : ByteArray) (annex : Option ByteArray) :
    checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr base sig key annex = .ok () ↔
    TaprootSigns {base with annex, spendPath := .keyPath} sig key :=
  (Bip340Transaction.keyPathChecker_iff ..).trans (signs_iff ..)

theorem tapscript_iff (ctx : TxContext) (base : TaprootSigHashContext) (f : ScriptFlags)
    (request : CoreScriptExecutionRequest) (pos : UInt32) (key sig : ByteArray)
    (transaction : ctx.taproot = some base) (version : request.sigVersion = .tapscript)
    (size : key.size = 32) (ecdsa : StackElement → StackElement → ByteArray → Bool) :
    checkSigWithEncoding ecdsa Schnorr.verify f
      (withCodeSeparatorPosition (typedScriptContext ctx request) pos) sig key = .ok true ↔
    TaprootSigns { base with
      annex := request.annex
      spendPath := .scriptPath request.scriptBytes request.leafVersion pos } sig key :=
  (Bip340Transaction.tapscriptCheck_iff ctx base f request pos key sig transaction version size ecdsa).trans
    (signs_iff ..)

theorem ecdsa_check_iff (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code sig key supplied : ByteArray) :
    (transactionSignatureOracle tx i amount v code).checkSig sig key supplied = true ↔
    sig.size ≠ 0 ∧ ∃ digest, EcdsaTransaction.fields tx i amount v code
      (UInt32.ofNat sig[sig.size-1]!.toNat) = .ok digest ∧
      EcdsaAccepts (sig.extract 0 (sig.size-1)) key digest := by
  simp only [EcdsaTransaction.check_iff, EcdsaTransaction.Accepts,
    ← EcdsaSpec.verify_iff, ecdsa_field_iff]

end LeanMiniscript.Extraction.GroupSignature
