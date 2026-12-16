import LeanMiniscript.Policy.Compiler
import LeanMiniscript.Miniscript.CompileConcrete
import LeanMiniscript.Miniscript.WitnessBudgetProofs
import LeanMiniscript.Extraction.MiniscriptCompilationProofs

namespace LeanMiniscript.Policy.WitnessObservation

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Script
open LeanMiniscript.Extraction

/-- Observe a native P2WSH witness including its compiled script. -/
def witness (policy : Policy) (env : SatEnv) : Option Witness := do
  let sane ← (compilePolicy .p2wsh policy).toOption
  let bytes ← (serializeScript (compileConcrete sane.checked.fragment)).toOption
  let args ← satisfyFinal sane.checked.fragment env
  return args ++ [bytes]

variable {a b : PubKey} {x y bytes : ByteArray} {env : SatEnv}

private theorem left_only (left : env.signatureFor a = some x)
    (absent : env.signatureFor b = none) :
    satisfyFinal (.or_b (.c (.pk_k a)) (.s (.c (.pk_k b)))) env =
      some [falseElement, x] := by
  simp only [satisfyFinal, satisfactionCandidates, keyCandidates, left, absent]
  rfl

private theorem both (left : env.signatureFor a = some x)
    (right : env.signatureFor b = some y) :
    satisfyFinal (.or_b (.c (.pk_k a)) (.s (.c (.pk_k b)))) env =
      some (if (serializeByteVector x).size ≤ (serializeByteVector y).size
        then [falseElement, x] else [y, falseElement]) := by
  simp only [satisfyFinal, satisfactionCandidates, keyCandidates, left, right]
  -- Both single-signature rows outrank the overcomplete DONTUSE row.
  change ((CandidateResult.select (.usable [falseElement, x] true)
    (.usable [y, falseElement] true)).select
      (.dontUse [y, x] true .nonCanonical)).finalWitness? = _
  rw [CandidateResult.select_signed]
  simp only [Witness.candidateCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split <;> split <;> first | rfl | omega

variable {p q : Nat} {sane : SaneFragment .p2wsh} {before after : SatEnv}

private theorem observe {policy : Policy} {args : Witness}
    (compiled : compilePolicy .p2wsh policy = .ok sane)
    (serialized : serializeScript (compileConcrete sane.checked.fragment) = .ok bytes)
    (generated : satisfyFinal sane.checked.fragment env = some args) :
    witness policy env = some (args ++ [bytes]) := by
  simp [witness, compiled, Except.toOption, serialized, generated]

/-- Adding the second policy key's signature preserves the full wire bytes
exactly when it does not undercut the first. The compiler shape fixes the
order of the two rows independently of either signing environment. -/
theorem twoKey_wire_iff
    (compiled : compilePolicy .p2wsh (.or p (.key a) q (.key b)) = .ok sane)
    (shape : sane.checked.fragment = .or_b (.c (.pk_k a)) (.s (.c (.pk_k b))))
    (serialized : serializeScript (compileConcrete sane.checked.fragment) = .ok bytes)
    (first : before.signatureFor a = some x) (absent : before.signatureFor b = none)
    (shared : after.signatureFor a = some x) (added : after.signatureFor b = some y) :
    ∃ u v, witness (.or p (.key a) q (.key b)) before = some u ∧
      witness (.or p (.key a) q (.key b)) after = some v ∧
      (serializeWitness u = serializeWitness v ↔
        (serializeByteVector x).size ≤ (serializeByteVector y).size) := by
  refine ⟨_, _, observe compiled serialized (shape.symm ▸ left_only first absent),
    observe compiled serialized (shape.symm ▸ both shared added), ?_⟩
  split
  · exact iff_of_true rfl ‹_›
  · refine iff_of_false (fun equal => ?_) ‹_›
    have sizes : Witness.wireSize [falseElement, x, bytes] =
        Witness.wireSize [y, falseElement, bytes] := congrArg ByteArray.size equal
    simp only [Witness.wireSize_eq, Witness.candidateCost, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at sizes
    omega

/-- When the first row wins, the two runs publish one accepted witness.
Only the original environment needs the run contract because the added
signature never reaches VerifyScript. -/
theorem twoKey_verified [PrimitiveModel]
    (compiled : compilePolicy .p2wsh (.or p (.key a) q (.key b)) = .ok sane)
    (shape : sane.checked.fragment = .or_b (.c (.pk_k a)) (.s (.c (.pk_k b))))
    (serialized : serializeScript (compileConcrete sane.checked.fragment) = .ok bytes)
    (first : before.signatureFor a = some x) (absent : before.signatureFor b = none)
    (shared : after.signatureFor a = some x) (added : after.signatureFor b = some y)
    (cost : (serializeByteVector x).size ≤ (serializeByteVector y).size)
    {scriptPubKey flags ctx oracles} (keyPath : CoreKeyPathChecker)
    (spend : CompiledScriptSpend .p2wsh bytes scriptPubKey [bytes])
    (run : CompiledScriptRun .p2wsh before flags ctx oracles bytes) :
    ∃ w, witness (.or p (.key a) q (.key b)) before = some w ∧
      witness (.or p (.key a) q (.key b)) after = some w ∧
      coreVerifyScript flags ctx oracles keyPath ByteArray.empty scriptPubKey w = .ok () := by
  have original : satisfyFinal sane.checked.fragment before = some [falseElement, x] := by
    rw [shape, left_only first absent]
  have extended : satisfyFinal sane.checked.fragment after = some [falseElement, x] := by
    rw [shape, both shared added, if_pos cost]
  have model : CompiledScriptBytes sane.checked.fragment bytes := by
    rw [shape] at serialized ⊢
    exact ⟨serialized, by simp [CoreFragment.keyHashInputs]⟩
  exact ⟨_, observe compiled serialized original, observe compiled serialized extended,
    p2wshSatisfaction sane bytes scriptPubKey [bytes] before flags ctx oracles keyPath _
      model spend run original⟩

end LeanMiniscript.Policy.WitnessObservation
