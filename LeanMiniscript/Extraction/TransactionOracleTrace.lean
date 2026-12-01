import LeanMiniscript.Script.ReachedOracleProofs
import LeanMiniscript.Extraction.GroupSignatureProofs
import LeanMiniscript.Bitcoin.Ripemd160Proofs

namespace LeanMiniscript.Extraction.TransactionOracleTrace

open LeanMiniscript.Bitcoin LeanMiniscript.Script ReachedOracle

/-- Mathematical answers to the six primitive calls. The ECDSA callback
uses the transaction input, scriptCode and hash-type byte. Schnorr receives
the digest computed by the calling Tapscript instruction. -/
noncomputable def spec (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) : CryptoOracle := by
  classical
  exact {
    sha256 := Sha256.digest, hash256 := fun x => Sha256.digest (Sha256.digest x)
    ripemd160 := Ripemd160.digest, hash160 := fun x => Ripemd160.digest (Sha256.digest x)
    checkSig := fun sig key _ => decide (EcdsaTransaction.Accepts tx i amount v code sig key)
    checkSchnorrSig := fun sig key msg => decide (Secp256k1.Group.SchnorrAccepts sig key msg) }

theorem implements (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (q : Call) :
    Agrees (transactionSignatureOracle tx i amount v code) (spec tx i amount v code) q := by
  classical
  cases q with
  | ecdsa sig key msg =>
    apply Bool.eq_iff_iff.mpr
    simpa only [Agrees, spec, decide_eq_true_eq] using EcdsaTransaction.check_iff tx i amount v code sig key msg
  | schnorr sig key msg =>
    apply Bool.eq_iff_iff.mpr
    simpa only [Agrees, spec, decide_eq_true_eq, transactionSignatureOracle, CryptoOracle.pureLeanHashes] using
      Secp256k1.Group.schnorr_sub_iff sig key msg
  | _ => simp [Agrees, transactionSignatureOracle, CryptoOracle.pureLeanHashes, spec,
      Sha256.hash_eq, Ripemd160.hash_eq, Ripemd160.hash160_eq]

/-- Agreement for every possible scriptCode, including the script returned by
legacy signature deletion. -/
theorem family_eq_spec (tx : Transaction) (i : Nat) (amount : UInt64) :
    transactionSignatureOracle tx i amount = spec tx i amount := by
  funext v code
  have h := implements tx i amount v code
  generalize transactionSignatureOracle tx i amount v code = impl at h ⊢
  generalize spec tx i amount v code = reference at h ⊢
  cases impl
  cases reference
  congr 1
  · exact funext fun b => h (.sha256 b)
  · exact funext fun b => h (.hash256 b)
  · exact funext fun b => h (.ripemd160 b)
  · exact funext fun b => h (.hash160 b)
  · exact funext fun s => funext fun k => funext fun d => h (.ecdsa s k d)
  · exact funext fun s => funext fun k => funext fun d => h (.schnorr s k d)

/-- At a fixed signing scriptCode the transaction evaluator has exactly the
big-step derivations obtained with the independent primitive specifications. -/
theorem eval_iff (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (script : Script) (stack alt : Stack) (flags : ScriptFlags)
    (ctx : TxContext) (result : ExecResult) :
    @Eval ⟨spec tx i amount v code⟩ script stack alt flags ctx result ↔
      evaluate (transactionSignatureOracle tx i amount v code) script stack alt flags ctx = result := by
  rw [family_eq_spec]
  exact @evaluate_model_iff ⟨spec tx i amount v code⟩ script stack alt flags ctx result

/-- The source-order runtime relation with the same primitives includes
skipped branches, first failures, both stacks and validation weight. -/
theorem runtimeEval_iff (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (script : Script) (state : RuntimeState) (flags : ScriptFlags)
    (ctx : TxContext) (result : WeightedResult) :
    @RuntimeEval ⟨spec tx i amount v code⟩ script state flags ctx result ↔
      evaluateRuntime (transactionSignatureOracle tx i amount v code) script state flags ctx = result := by
  rw [family_eq_spec]
  exact @runtime_model_iff ⟨spec tx i amount v code⟩ script state flags ctx result

/-- The concrete runtime and the independent mathematical primitives agree
on successes, failures, both stacks and remaining validation weight. -/
theorem runtime_spec (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (script : Script) (state : RuntimeState) (f : ScriptFlags) (ctx : TxContext) :
    evaluateRuntime (transactionSignatureOracle tx i amount v code) script state f ctx =
      evaluateRuntime (spec tx i amount v code) script state f ctx :=
  runtime_eq _ _ _ _ _ _ fun q _ => implements tx i amount v code q

/-- Interpretation of the legacy opaque model symbols on the actual
primitive calls. The implementation-to-specification equalities are
unconditional. The abstract model needs an interpretation on these inputs. -/
def ModelsCalls (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (script : Script) (state : RuntimeState) (f : ScriptFlags) (ctx : TxContext) : Prop :=
  Agreement (spec tx i amount v code) CryptoOracle.model
    (calls (transactionSignatureOracle tx i amount v code) script state f ctx)

theorem runtime_model (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (script : Script) (state : RuntimeState) (f : ScriptFlags) (ctx : TxContext)
    (localModel : ModelsCalls tx i amount v code script state f ctx) :
    evaluateRuntime (transactionSignatureOracle tx i amount v code) script state f ctx =
      evaluateRuntime CryptoOracle.model script state f ctx := by
  apply runtime_eq
  intro q mem
  have impl := implements tx i amount v code q
  have interpret := localModel q mem
  cases q <;> exact impl.trans interpret

end LeanMiniscript.Extraction.TransactionOracleTrace
