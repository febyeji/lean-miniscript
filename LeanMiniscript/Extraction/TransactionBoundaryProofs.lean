import LeanMiniscript.Extraction.IndependentBoundaryProofs
import LeanMiniscript.Extraction.TransactionOracleTrace

namespace LeanMiniscript.Extraction.VerifyBoundary

open LeanMiniscript.Bitcoin LeanMiniscript.Script

/-- Key-path failures in order. A malformed explicit hash type and a missing
SINGLE output both fail before the group signature check. -/
noncomputable def keyVerdict (base : TaprootSigHashContext) : CoreKeyPathChecker := by
  classical
  exact fun sig key annex =>
    if sig.size ≠ 64 ∧ sig.size ≠ 65 then .error (.script .schnorrSigSize)
    else if Bip340Transaction.WireEncoding sig then
      match Bip341.signatureMessage { base with annex, spendPath := .keyPath }
          (if sig.size = 65 then sig[64]! else 0) with
      | .error _ => .error (.script .schnorrSigHashType)
      | .ok bytes =>
        if Secp256k1.Group.SchnorrAccepts (sig.extract 0 64) key (taggedHash "TapSighash" bytes)
        then .ok () else .error (.script .schnorrSig)
    else .error (.script .schnorrSigHashType)

theorem keyVerdict_eq (base : TaprootSigHashContext) :
    checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr base = keyVerdict base := by
  classical
  funext sig key annex
  unfold checkNativeTaprootKeyPath keyVerdict
  by_cases width : sig.size ≠ 64 ∧ sig.size ≠ 65
  · simp [checkSchnorrSignatureEncoding, width, Except.mapError, bind, Except.bind]
  rw [if_neg width]
  by_cases enc : Bip340Transaction.WireEncoding sig
  · rw [if_pos enc, (Bip340Transaction.wireEncoding_iff sig).mpr enc]
    simp only [beq_iff_eq, Bip341.taprootSignatureHash_eq]
    cases Bip341.signatureMessage { base with annex, spendPath := .keyPath }
        (if sig.size = 65 then sig[64]! else 0) <;>
      simp [Except.map, Except.mapError, bind, Except.bind, CryptoOracle.pureLeanSchnorr,
        CryptoOracle.pureLeanHashes, Secp256k1.Group.schnorr_sub_iff, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]
  · rw [if_neg enc]
    rw [← Bip340Transaction.wireEncoding_iff] at enc
    have bad : checkSchnorrSignatureEncoding sig = .error .schnorrSigHashType := by
      unfold checkSchnorrSignatureEncoding at enc ⊢
      split
      · rename_i h
        exact (width (by simpa using h)).elim
      · rename_i size
        rw [if_neg size] at enc
        split
        · rfl
        · rename_i validType
          rw [if_neg validType] at enc
          exact (enc rfl).elim
    rw [bad]
    rfl

/-- The initial BASE context keeps the entire spent vector for Taproot. -/
def inputContext (tx : Transaction) (spent : Array TxOutput) (i : Nat) : TxContext :=
  { version := tx.signedVersion, locktime := tx.locktime.toNat, sequence := tx.inputs[i]!.sequence.toNat
    sigHash := ByteArray.empty, taproot := some ⟨tx, spent, i, none, .keyPath⟩ }

def HashWidths (tx : Transaction) : Prop :=
  ∀ input ∈ tx.inputs, input.previousOutput.txid.size = 32

/-- These are setup failures of the Lean input API, before Core's script pair. -/
noncomputable def prepareInput (tx : Transaction) (spent : Array TxOutput) (i : Nat) :
    Except SighashError TxContext := by
  classical
  exact if i < tx.inputs.size ∧ i < 2^32 then
    if spent.size = tx.inputs.size then
      if HashWidths tx then .ok (inputContext tx spent i) else .error .outpointHashSize
    else .error .spentOutputCount
  else .error .inputIndex

theorem prepareInput_eq (tx : Transaction) (spent : Array TxOutput) (i : Nat) :
    TxContext.fromTaproot ⟨tx, spent, i, none, .keyPath⟩ .base = prepareInput tx spent i := by
  classical
  have hashes : tx.inputs.any (fun x => x.previousOutput.txid.size != 32) = false ↔ HashWidths tx := by
    rw [Array.any_eq_false']
    simp [HashWidths]
  unfold TxContext.fromTaproot validateTaprootContext prepareInput
  by_cases idx : i < tx.inputs.size ∧ i < 2^32
  · have good : ¬(i ≥ tx.inputs.size ∨ i > 4294967295) := by omega
    rw [if_pos idx]
    by_cases count : spent.size = tx.inputs.size
    · rw [← hashes]
      cases tx.inputs.any (fun x => x.previousOutput.txid.size != 32) <;>
        simp [good, count, inputContext, bind, Except.bind, pure, Except.pure]
    · simp [good, count, bind, Except.bind]
  · have bad : i ≥ tx.inputs.size ∨ i > 4294967295 := by omega
    rw [if_neg idx]
    simp [bad, bind, Except.bind]

abbrev InputResult := Except TransactionVerificationError Unit

/-- The indexed script pair uses the amount from that same prevout for
BIP143 and the ordered spent vector for both Taproot paths. -/
def ScriptDecides (f : CoreVerificationFlags) (tx : Transaction) (spent : Array TxOutput)
    (i : Nat) (wire : List ByteArray) (ctx : TxContext) : Verdict → Prop :=
  Decides (executeCoreScript f ctx (TransactionOracleTrace.spec tx i spent[i]!.amount))
    (keyVerdict ⟨tx, spent, i, none, .keyPath⟩) f wire
    (byteRules f tx.inputs[i]!.scriptSig spent[i]!.scriptPubKey wire)

def InputDecides (f : CoreVerificationFlags) (tx : Transaction) (spent : Array TxOutput)
    (i : Nat) (wire : List ByteArray) (result : InputResult) : Prop :=
  match prepareInput tx spent i with
  | .error e => result = .error (.context e)
  | .ok ctx => ∃ v, ScriptDecides f tx spent i wire ctx v ∧
    result = v.mapError .verification

theorem transaction_decides (f : CoreVerificationFlags) (valid : f.Admissible)
    (tx : Transaction) (spent : Array TxOutput) (i : Nat) (wire : List ByteArray) (result : InputResult) :
    verifyTransactionInput f tx spent i wire = result ↔ InputDecides f tx spent i wire result := by
  rw [verifyTransactionInput_eq_core]
  simp only [InputDecides, prepareInput_eq]
  cases prepareInput tx spent i with
  | error => exact eq_comm
  | ok ctx =>
    simp only [ScriptDecides, ← TransactionOracleTrace.family_eq_spec, ← keyVerdict_eq, ← core_decides _ valid,
      exists_eq_left']
    exact eq_comm

end LeanMiniscript.Extraction.VerifyBoundary
