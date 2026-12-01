import LeanMiniscript.Extraction.GeneratorEnvironmentProofs

namespace LeanMiniscript.Extraction.GeneratorEnvironment

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Script WitnessMaterial

/-- A constant 32-byte preimage used outside the fragment. -/
def defaultSample (b : UInt8) : ByteArray := ⟨Array.replicate 32 b⟩

set_option maxRecDepth 65536 in
/-- The four implemented hashes distinguish these two 32-byte inputs. Use
the proved finite padding formula for kernel reduction of the hash loops. -/
private theorem distinctSamples :
    defaultsOK (CryptoOracle.pureLeanHashes (fun _ _ _ => false)) (defaultSample 0) (defaultSample 1) = true := by
  simp only [defaultsOK, CryptoOracle.pureLeanHashes, LeanHash160.hash160,
    LeanHash160.RIPEMD160.hash, LeanHash160.SHA256.hash, HashBlocks.padding_eq]
  decide +kernel

theorem transaction_defaults (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) :
    defaultsOK (transactionSignatureOracle tx i amount v code) (defaultSample 0) (defaultSample 1) = true :=
  distinctSamples

/-- On the abstract path, only agreement on the eight hash calls remains
for constructing these defaults. The concrete half is kernel checked. -/
def HashDefaults.of_transaction {tx : Transaction} {i : Nat} {amount : UInt64}
    {v : SignatureVersion} {code : ByteArray}
    (model : ReachedOracle.Agreement (transactionSignatureOracle tx i amount v code) CryptoOracle.model
      (defaultCalls (defaultSample 0) (defaultSample 1))) : HashDefaults :=
  .of_samples (transaction_defaults tx i amount v code) model

private def outsideOpening (l : HashLock) : ByteArray :=
  if digest (CryptoOracle.pureLeanHashes (fun _ _ _ => false)) l (defaultSample 0) = l.expected then defaultSample 1 else defaultSample 0

private theorem outside_misses (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) (l : HashLock) :
    (outsideOpening l).size = 32 ∧ opens (transactionSignatureOracle tx i amount v code) l (outsideOpening l) = false := by
  have h := distinctSamples
  simp only [defaultsOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨s0, s1⟩, sha⟩, double⟩, ripemd⟩, hash⟩ := h
  let o := CryptoOracle.pureLeanHashes (fun _ _ _ => false)
  have different : digest o l (defaultSample 0) ≠ digest o l (defaultSample 1) := by
    cases l <;> first | exact sha | exact double | exact ripemd | exact hash
  have same (b : ByteArray) : digest (transactionSignatureOracle tx i amount v code) l b = digest o l b := by
    cases l <;> rfl
  simp only [opens, same, outsideOpening]
  change (if digest o l (defaultSample 0) = l.expected then defaultSample 1 else defaultSample 0).size = 32 ∧ _
  split <;> simp_all [ne_comm]

/-- All signature versions reject an empty signature at every key when
verification uses the transaction's actual ECDSA and Schnorr callbacks. -/
theorem transaction_emptySignature (tx : Transaction) (i : Nat) (amount : UInt64) (code : ByteArray)
    (ctx : TxContext) (k : PubKey) :
    signs (transactionSignatureOracle tx i amount ctx.sigVersion code) ctx falseElement k = false := by
  cases h : ctx.sigVersion <;>
    simp [signs, verifySigFor, checkedVerifySigFor, h, transactionSignatureOracle, CryptoOracle.pureLeanHashes, show falseElement = ByteArray.empty from rfl]

/-- Outside the fragment, return no signature or positive opening and choose
a 32-byte negative opening with a different concrete digest. -/
def concreteEnv (root : CoreFragment) (env : SatEnv) : SatEnv :=
  restrictWith root env outsideOpening

/-- A passing check on this input and scriptCode gives the global concrete
environment contract, signature encoding, and identical generator choices. -/
theorem concreteEnv_sound {tx : Transaction} {i : Nat} {amount : UInt64} {code : ByteArray}
    {root : CoreFragment} {flags : ScriptFlags} {env : SatEnv}
    (checked : materialOK (transactionSignatureOracle tx i amount env.txCtx.sigVersion code) flags root env = true) :
    SoundFor (transactionSignatureOracle tx i amount env.txCtx.sigVersion code) (concreteEnv root env) ∧
    (concreteEnv root env).EncodingSound flags ∧
    satisfactionCandidates root (concreteEnv root env) = satisfactionCandidates root env := by
  obtain ⟨sound, encoding⟩ := restrictWith_sound checked (transaction_emptySignature tx i amount code env.txCtx)
    (outside_misses tx i amount env.txCtx.sigVersion code)
  exact ⟨sound, encoding, restrictWith_candidates root env outsideOpening⟩

theorem concreteEnv_disclosure (root : CoreFragment) (env : SatEnv) (o : CryptoOracle)
    (flags : ScriptFlags) (args : Witness) :
    slotCheck o (concreteEnv root env) root args = slotCheck o env root args ∧
    roleCheck o (concreteEnv root env) flags root args = roleCheck o env flags root args :=
  restrictWith_disclosure root env outsideOpening o flags args

end LeanMiniscript.Extraction.GeneratorEnvironment
