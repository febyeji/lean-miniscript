import LeanMiniscript.Bitcoin.EcdsaProofs
import LeanMiniscript.Bitcoin.LegacySigningProofs
import LeanMiniscript.Bitcoin.Bip143Proofs
import LeanMiniscript.Script.DerPolicyProofs
import LeanMiniscript.Extraction.TransactionSignatures

namespace LeanMiniscript.Extraction.EcdsaTransaction
open LeanMiniscript.Bitcoin LeanMiniscript.Script

/-- BASE includes the historical SINGLE constant. Witness v0 signs the
double hash of the ten BIP143 fields, including the spent amount. -/
def fields (tx : Transaction) (index : Nat) (amount : UInt64) (version : SignatureVersion)
    (code : ByteArray) (mode : UInt32) : Except LegacySighashError ByteArray :=
  if version = .witnessV0 then (Bip143.signatureMessage tx index code amount mode).map doubleSHA256
  else (LegacySigning.signingData tx index code mode).map LegacySigningData.digest

def Accepts (tx : Transaction) (index : Nat) (amount : UInt64) (version : SignatureVersion)
    (code sig key : ByteArray) : Prop :=
  sig.size ≠ 0 ∧ ∃ digest, fields tx index amount version code
    (UInt32.ofNat sig[sig.size-1]!.toNat) = .ok digest ∧
      EcdsaSpec.Accepts (sig.extract 0 (sig.size-1)) key digest

private theorem hash_eq (tx : Transaction) (index : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (mode : UInt32) :
    (if v == .witnessV0 then witnessV0SignatureHash tx index code amount mode
      else legacySignatureHash tx index code mode) = fields tx index amount v code mode := by
  have base : legacySignatureHash tx index code mode =
      (LegacySigning.signingData tx index code mode).map LegacySigningData.digest := by
    rw [legacySignatureHash, LegacySigning.legacySigningData_eq]
  cases v <;> first | exact base | exact Bip143.witnessV0SignatureHash_eq ..

theorem check_iff (tx : Transaction) (index : Nat) (amount : UInt64) (v : SignatureVersion)
    (code sig key supplied : ByteArray) :
    (transactionSignatureOracle tx index amount v code).checkSig sig key supplied = true ↔
      Accepts tx index amount v code sig key := by
  simp only [transactionSignatureOracle, CryptoOracle.pureLeanHashes, Accepts, hash_eq, beq_iff_eq]
  by_cases empty : sig.size = 0
  · simp [empty]
  · have ne : sig ≠ ByteArray.empty := fun h => empty (h ▸ rfl)
    cases fields tx index amount v code (UInt32.ofNat sig[sig.size-1]!.toNat) <;>
      simp [ne, EcdsaSpec.verify_iff]

open Classical in
noncomputable def checker (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code sig key : ByteArray) (_ : ByteArray) : Bool := decide (Accepts tx i amount v code sig key)

private theorem check_eq (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) : (transactionSignatureOracle tx i amount v code).checkSig = checker tx i amount v code := by
  funext sig key supplied
  apply Bool.eq_iff_iff.mpr
  simpa only [checker, decide_eq_true_eq] using check_iff tx i amount v code sig key supplied

/-- Replace every reached ECDSA check in single and multisignature matching.
Both sides retain the Script flag checks, their first error and NULLFAIL. -/
theorem opcodeChecks_eq (tx : Transaction) (i : Nat) (amount : UInt64) (ctx : TxContext)
    (code : ByteArray) (flags : ScriptFlags) :
    let oracle := transactionSignatureOracle tx i amount ctx.sigVersion code
    let equation := checker tx i amount ctx.sigVersion code
    checkSigWithEncoding oracle.checkSig oracle.checkSchnorrSig flags ctx =
        checkSigWithEncoding equation oracle.checkSchnorrSig flags ctx ∧
      checkMultiSigFor oracle.checkSig flags ctx = checkMultiSigFor equation flags ctx := by
  dsimp only
  rw [check_eq]
  exact ⟨rfl,rfl⟩

end LeanMiniscript.Extraction.EcdsaTransaction
