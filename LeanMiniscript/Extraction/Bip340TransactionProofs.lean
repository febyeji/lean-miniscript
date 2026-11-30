import LeanMiniscript.Bitcoin.Bip340Proofs
import LeanMiniscript.Extraction.TransactionVerificationProofs
import LeanMiniscript.Extraction.TaprootTransactionProofs

namespace LeanMiniscript.Extraction.Bip340Transaction

open LeanMiniscript.Script LeanMiniscript.Bitcoin

/-- BIP341's implicit DEFAULT or one of the six explicit hash-type bytes. -/
def WireEncoding (sig : ByteArray) : Prop :=
  sig.size = 64 ∨ (sig.size = 65 ∧ sig[64]! ∈ ([1, 2, 3, 0x81, 0x82, 0x83] : List UInt8))

theorem wireEncoding_iff (sig : ByteArray) :
    checkSchnorrSignatureEncoding sig = .ok () ↔ WireEncoding sig := by
  unfold checkSchnorrSignatureEncoding WireEncoding
  by_cases s64 : sig.size = 64
  · simp [s64]
  · by_cases s65 : sig.size = 65
    · simp [s65]
      grind
    · simp [s64, s65]

def Signs (ctx : TaprootSigHashContext) (sig key : ByteArray) : Prop :=
  WireEncoding sig ∧ ∃ bytes,
    Bip341.signatureMessage ctx (if sig.size == 65 then sig[64]! else 0) = .ok bytes ∧
    Bip340.Accepts (sig.extract 0 64) key (taggedHash "TapSighash" bytes)

private theorem digest_iff (ctx : TaprootSigHashContext) (sig key : ByteArray) :
    (∃ digest, taprootSignatureHash ctx (if sig.size == 65 then sig[64]! else 0) = .ok digest ∧
      Schnorr.verify (sig.extract 0 64) key digest = true) ↔
    ∃ bytes, Bip341.signatureMessage ctx (if sig.size == 65 then sig[64]! else 0) = .ok bytes ∧
      Bip340.Accepts (sig.extract 0 64) key (taggedHash "TapSighash" bytes) := by
  rw [Bip341.taprootSignatureHash_eq]
  cases Bip341.signatureMessage ctx _ <;> simp [Except.map, Bip340.verify_iff]

/-- The concrete checker used by verifyTransactionInput accepts precisely
the key-path field message signed under the x-only key and wire annex. -/
theorem keyPathChecker_iff (base : TaprootSigHashContext) (sig key : ByteArray) (annex : Option ByteArray) :
    checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr base sig key annex = .ok () ↔
      Signs { base with annex, spendPath := .keyPath } sig key := by
  simp only [Signs, ← wireEncoding_iff, ← digest_iff, checkNativeTaprootKeyPath]
  cases checkSchnorrSignatureEncoding sig with
  | error => simp [Except.mapError, bind, Except.bind]
  | ok u =>
    cases u
    cases taprootSignatureHash { base with annex, spendPath := .keyPath }
        (if sig.size == 65 then sig[64]! else 0) with
    | error => simp [Except.mapError, bind, Except.bind]
    | ok digest =>
      simp only [Except.mapError, bind, Except.bind, CryptoOracle.pureLeanSchnorr, CryptoOracle.pureLeanHashes]
      by_cases h : Schnorr.verify (sig.extract 0 64) key digest = true <;>
        simp [h, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem nativeKeyPath_iff (f : CoreVerificationFlags) (tx : Transaction) (spent : Array TxOutput)
    (index : Nat) (key sig : ByteArray) (annex : Option ByteArray) {ctx : TxContext}
    (setup : TxContext.fromTaproot ⟨tx, spent, index, none, .keyPath⟩ = .ok ctx)
    (size : key.size = 32) (truth : castToBool key = true) (enabled : f.witness = true)
    (active : f.taproot = true) (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50) :
    verifyNativeTaprootTransaction CryptoOracle.pureLeanSchnorr f tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ key) ([sig] ++ annex.toList) = .ok () ↔
      Signs ⟨tx, spent, index, annex, .keyPath⟩ sig key := by
  rw [verifyNativeTaprootTransaction_keyPath_iff _ _ _ _ _ _ _ _ setup size truth enabled active tag]
  unfold Signs
  exact and_congr (wireEncoding_iff sig) (digest_iff ⟨tx, spent, index, annex, .keyPath⟩ sig key)

/-- The checked signature operation reached by tapscript CHECKSIG,
CHECKSIGVERIFY and CHECKSIGADD for a current-version (32-byte) key. -/
theorem tapscriptCheck_iff (ctx : TxContext) (base : TaprootSigHashContext) (f : ScriptFlags)
    (request : CoreScriptExecutionRequest) (pos : UInt32) (key sig : ByteArray)
    (transaction : ctx.taproot = some base) (version : request.sigVersion = .tapscript)
    (size : key.size = 32) (ecdsa : StackElement → StackElement → ByteArray → Bool) :
    checkSigWithEncoding ecdsa Schnorr.verify f
        (withCodeSeparatorPosition (typedScriptContext ctx request) pos) sig key = .ok true ↔
      Signs { base with
        annex := request.annex
        spendPath := .scriptPath request.scriptBytes request.leafVersion pos } sig key := by
  let signing := { base with
    annex := request.annex
    spendPath := .scriptPath request.scriptBytes request.leafVersion pos }
  have ver : (withCodeSeparatorPosition (typedScriptContext ctx request) pos).sigVersion = .tapscript := version
  unfold checkSigWithEncoding checkedVerifySigFor
  rw [ver, signatureHashFor_tapscript_message _ _ _ _ _ transaction version]
  by_cases empty : sig.size = 0
  · simp [checkSigEncodingFor, size, empty, Signs, WireEncoding, pure, Except.pure]
  have neBytes : sig ≠ ByteArray.empty := by rintro rfl; exact empty rfl
  have encoded : checkSigEncodingFor f .tapscript sig key = checkSchnorrSignatureEncoding sig := by
    simp [checkSigEncodingFor, size, neBytes]
  rw [encoded]
  simp only [Signs, ← wireEncoding_iff, size, ↓reduceIte]
  cases enc : checkSchnorrSignatureEncoding sig with
  | error => simp
  | ok u =>
    cases u
    cases msg : Bip341.signatureMessage signing (if sig.size == 65 then sig[64]! else 0) with
    | error => simp [signing] at msg; simp [msg, Except.map, Except.mapError, neBytes]
    | ok bytes =>
      simp [signing] at msg
      cases h : Schnorr.verify (sig.extract 0 64) key (taggedHash "TapSighash" bytes) <;>
        simp [msg, Except.map, Except.mapError, h, ← Bip340.verify_iff, neBytes]

end LeanMiniscript.Extraction.Bip340Transaction
