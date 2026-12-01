import LeanMiniscript.Extraction.CompilerKeyHashProofs
import LeanMiniscript.Extraction.ConcreteGeneratorEnvironmentProofs

namespace LeanMiniscript.Extraction.NativeTransaction

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Script
open GeneratorEnvironment WitnessMaterial

/-- The concrete compiler and the relational compiler embed identical PKH
bytes when the relational primitives come from this transaction. -/
theorem compiledBytes (tx : Transaction) (i : Nat) (amount : UInt64) (v : SignatureVersion)
    (code : ByteArray) {root : CoreFragment} {bytes : ByteArray}
    (serialized : serializeScript (compileConcrete root) = .ok bytes) :
    @CompiledScriptBytes ⟨transactionSignatureOracle tx i amount v code⟩ root bytes :=
  @CompiledScriptBytes.of_concrete ⟨transactionSignatureOracle tx i amount v code⟩ _ _
    serialized (fun _ _ => rfl)

/-- One finite transaction check supplies the soundness and encoding premises
for the restricted provider and preserves both generator projections. -/
theorem generatorMaterial {tx : Transaction} {i : Nat} {amount : UInt64} {code : ByteArray}
    {root : CoreFragment} {flags : ScriptFlags} {env : SatEnv}
    (checked : materialOK (transactionSignatureOracle tx i amount env.txCtx.sigVersion code) flags root env = true) :
    @SatEnv.Sound ⟨transactionSignatureOracle tx i amount env.txCtx.sigVersion code⟩ (concreteEnv root env) ∧
      (concreteEnv root env).EncodingSound flags ∧
      satisfactionCandidates root (concreteEnv root env) = satisfactionCandidates root env := by
  obtain ⟨sound, encoding, candidates⟩ := concreteEnv_sound checked
  exact ⟨(@soundFor_model_iff ⟨transactionSignatureOracle tx i amount env.txCtx.sigVersion code⟩ _).mp sound,
    encoding, candidates⟩

/-- Knowledge assumptions for one published satisfaction and one competing
witness. Both signature predicates use the same input's signing context.
Second-preimage assumptions concern the disclosed openings and fragment keys. -/
structure ThirdPartyKnowledge (o : CryptoOracle) (ctx : TxContext) (root : CoreFragment)
    (args other : Witness) : Prop where
  signatureReuse : ∀ b ∈ other, ∀ k ∈ root.keys, signs o ctx b k = true → b ∈ args
  signatureKeyBinding : ∀ b ∈ other, ∀ k ∈ root.keys, ∀ j ∈ root.keys,
    signs o ctx b k = true → signs o ctx b j = true → k = j
  preimageSecrecy : ∀ l ∈ root.hashLocks, (¬ ∃ a ∈ args, opens o l a = true) →
    ∀ b ∈ other, opens o l b = false
  lockSecondPreimage : ∀ l ∈ root.hashLocks, ∀ a ∈ args, opens o l a = true →
    ∀ b ∈ other, opens o l b = true → b = a
  keySecondPreimage : ∀ k ∈ root.keys, ∀ b ∈ other, o.hash160 b = o.hash160 k.bytes → b = k.bytes

theorem ThirdPartyKnowledge.witness {o ctx root args other}
    (knowledge : ThirdPartyKnowledge o ctx root args other) :
    @ThirdPartyWitness ⟨o⟩ root ctx args other := by
  letI : PrimitiveModel := ⟨o⟩
  have agreement := agreesOn_of_refines (o := o) CryptoOracle.model_refines ctx root other
  refine ⟨fun b hb k hk j hj ne sk sj => ne (knowledge.signatureKeyBinding b hb k hk j hj sk sj),
    knowledge.signatureReuse, ?_, fun b hb k hk eq => knowledge.keySecondPreimage k hk b hb eq⟩
  intro b hb l hl opening
  have hit := (agreement.lock b hb l hl).mpr opening
  by_cases known : ∃ a ∈ args, opens o l a = true
  · obtain ⟨a, ha, opening⟩ := known
    rwa [knowledge.lockSecondPreimage l hl a ha opening b hb hit]
  · rw [knowledge.preimageSecrecy l hl known b hb] at hit
    contradiction

/-- The slot test reads the original provider's disclosed bytes. Its verdict
is the recovery premise for the generator restricted to this fragment. -/
theorem hashSlotRecovery_iff (o : CryptoOracle) (env : SatEnv) (root : CoreFragment) (args : Witness) :
    slotCheck o env root args = true ↔ @LocalHashSlotRecovery ⟨o⟩ root (concreteEnv root env) args := by
  letI : PrimitiveModel := ⟨o⟩
  rw [← (concreteEnv_disclosure root env o {} args).1]
  exact slotCheck_iff (agreesOn_of_refines (o := o) CryptoOracle.model_refines ..)

/-- P2WSH checks whether a reusable opening also passes a signature check
at a key of this fragment under the selected flags. -/
theorem roleSeparation_iff (o : CryptoOracle) (env : SatEnv) (flags : ScriptFlags) (root : CoreFragment)
    (args : Witness) : roleCheck o env flags root args = true ↔
      @LocalPreimageSignatureDisjoint ⟨o⟩ root (concreteEnv root env) flags args := by
  letI : PrimitiveModel := ⟨o⟩
  rw [← (concreteEnv_disclosure root env o flags args).2]
  exact roleCheck_iff (agreesOn_of_refines (o := o) CryptoOracle.model_refines ..)

end LeanMiniscript.Extraction.NativeTransaction
