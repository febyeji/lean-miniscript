import LeanMiniscript.Policy.CompilerProofs
import LeanMiniscript.Miniscript.SatisfactionAvailabilityProofs
import LeanMiniscript.Extraction.MiniscriptObligations
import LeanMiniscript.Properties.NonMalleability

namespace LeanMiniscript.Extraction

open LeanMiniscript.Script LeanMiniscript.Miniscript LeanMiniscript.Policy LeanMiniscript.Properties

/-- Final witness generation, witness-element bounds, static resource limits and
Core VerifyScript acceptance for the same compiled policy and spend. -/
def PolicyCoreSatisfaction {context : ScriptContext} (policy : Policy) (sane : SaneFragment context)
    (bytes scriptPubKey : ByteArray) (suffix : List ByteArray) (env : SatEnv)
    (flags : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker) : Prop :=
  CompiledScriptBytes sane.checked.fragment bytes →
  CompiledScriptSpend context bytes scriptPubKey suffix →
  CompiledScriptRun context env flags ctx oracles bytes →
  (policy.eval env.material = true ↔ ∃ arguments,
    satisfyFinal sane.checked.fragment env = some arguments ∧ arguments.ItemsBounded ∧
    WithinResourceLimits context sane.checked.fragment ∧
    coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey (arguments ++ suffix) = .ok ())

private theorem core_satisfaction {context policy} {sane : SaneFragment context} {env : SatEnv}
    (meaning : (satisfactionCandidates sane.checked.fragment env).sat.Possible ↔
      policy.eval env.material = true) {bytes scriptPubKey suffix flags ctx oracles keyPath} :
    PolicyCoreSatisfaction policy sane bytes scriptPubKey suffix env flags ctx oracles keyPath := by
  intro serialized spend run
  constructor
  · intro satisfied
    obtain ⟨arguments, generated⟩ := sane.satisfyFinal_of_possible env (meaning.mpr satisfied)
    have core : CompiledSatisfaction context := by
      cases context <;> first | exact p2wshSatisfaction | exact tapscriptSatisfaction
    have accepted := core sane _ _ _ _ _ _ _ keyPath _ serialized spend run generated
    obtain ⟨_, _, _, _, modeled, sound, encoding, transaction, _⟩ := run
    have version : ModeledContextVersion context env.txCtx := by
      rw [transaction]; cases context <;> rfl
    exact ⟨arguments, generated, satisfyFinal_itemsBounded sane.validMiniscript sound encoding
      version modeled generated, sane.withinResourceLimits, accepted⟩
  · rintro ⟨_, generated, _⟩
    obtain ⟨candidate, selected, _⟩ := satisfyFinal_some_candidate generated
    exact meaning.mp (selected ▸ CandidateResult.candidate_possible candidate)

/-- Material satisfies the policy precisely when its sane checked result
generates a bounded witness that passes the Core verifier. -/
theorem compilePolicyChecked_core_satisfy_sound {context policy} {sane : SaneFragment context}
    (compiled : compilePolicyChecked context policy = some sane.checked)
    (bytes scriptPubKey : ByteArray) (suffix : List ByteArray) (env : SatEnv)
    (flags : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker) :
    PolicyCoreSatisfaction policy sane bytes scriptPubKey suffix env flags ctx oracles keyPath :=
  core_satisfaction (compilePolicyChecked_satisfactionPossible_iff compiled env)

/-- The compiler that selects a sane candidate directly has the same
material-to-VerifyScript equivalence for its selected fragment. -/
theorem compilePolicy_core_satisfy_sound {context policy} {sane : SaneFragment context}
    (compiled : compilePolicy context policy = .ok sane)
    (bytes scriptPubKey : ByteArray) (suffix : List ByteArray) (env : SatEnv)
    (flags : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker) :
    PolicyCoreSatisfaction policy sane bytes scriptPubKey suffix env flags ctx oracles keyPath :=
  core_satisfaction (compilePolicy_satisfactionPossible_iff compiled env)

/-- Every accepting third-party witness for the same spend equals the
published final satisfaction and has canonical candidate provenance. -/
theorem compilePolicyChecked_core_nonMalleable {context policy} {sane : SaneFragment context}
    (compiled : compilePolicyChecked context policy = some sane.checked)
    {bytes scriptPubKey suffix env flags ctx oracles keyPath arguments other}
    (serialized : CompiledScriptBytes sane.checked.fragment bytes)
    (spend : CompiledScriptSpend context bytes scriptPubKey suffix)
    (run : CompiledScriptRun context env flags ctx oracles bytes)
    (generated : satisfyFinal sane.checked.fragment env = some arguments)
    (thirdParty : ThirdPartyWitness sane.checked.fragment env.txCtx arguments other)
    (recover : LocalHashSlotRecovery sane.checked.fragment env arguments)
    (disjoint : context = .p2wsh →
      LocalPreimageSignatureDisjoint sane.checked.fragment env flags.script arguments)
    (accepted : coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey
      (other ++ suffix) = .ok ()) :
    policy.eval env.material = true ∧ other = arguments ∧
      CanonicalSatisfaction sane.checked.fragment env other := by
  have core : CompiledNonMalleability context := by
    cases context <;> first | exact p2wshNonMalleability | exact tapscriptNonMalleability
  have equal := core sane _ _ _ _ _ _ _ _ _ _ serialized spend run generated
    (by cases context <;> first | exact ⟨thirdParty, recover, disjoint rfl⟩ | exact ⟨thirdParty, recover⟩)
    accepted
  have nm : NonMalleable context sane.checked.fragment :=
    ⟨sane.validMiniscript, sane.noDuplicateKeys, _, sane.hasMalleability, sane.nonMalleable⟩
  obtain ⟨candidate, selected, _⟩ := satisfyFinal_some_candidate generated
  exact ⟨(compilePolicyChecked_satisfactionPossible_iff compiled env).mp
    (selected ▸ CandidateResult.candidate_possible candidate), equal,
    equal ▸ nm.canonicalSatisfaction (satisfyFinal_some_satisfy generated)⟩

/-- A generated dissatisfaction for a dissatisfiable checked policy fragment
reaches EVAL_FALSE under Core's resource checks. -/
theorem compilePolicyChecked_core_dissatisfy_sound {context policy} {sane : SaneFragment context}
    (_compiled : compilePolicyChecked context policy = some sane.checked)
    {bytes scriptPubKey suffix env flags ctx oracles keyPath arguments}
    (serialized : CompiledScriptBytes sane.checked.fragment bytes)
    (spend : CompiledScriptSpend context bytes scriptPubKey suffix)
    (run : CompiledScriptRun context env flags ctx oracles bytes)
    (dissatisfiable : ValidDissatisfiableMiniscript context sane.checked.fragment)
    (generated : dissatisfy sane.checked.fragment env = some arguments) :
    coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey
      (arguments ++ suffix) = .error (.script .evalFalse) := by
  have core : CompiledDissatisfaction context := by
    cases context <;> first | exact p2wshDissatisfaction | exact tapscriptDissatisfaction
  exact core sane _ _ _ _ _ _ _ _ _ serialized spend run dissatisfiable generated

end LeanMiniscript.Extraction
