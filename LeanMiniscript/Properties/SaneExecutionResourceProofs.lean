import LeanMiniscript.Miniscript.Sane
import LeanMiniscript.Properties.ResourceCompilerMetricProofs
import LeanMiniscript.Properties.ResourcePathProofs
import LeanMiniscript.Properties.SatisfactionExecutionResourceProofs
import LeanMiniscript.Properties.SatisfactionSignatureBudgetProofs
import LeanMiniscript.Script.RuntimeCompletenessProofs
import LeanMiniscript.Script.RuntimeExecutedOpsProofs

namespace LeanMiniscript.Properties

open LeanMiniscript.Miniscript
open LeanMiniscript.Script

private theorem resourceLimitComponents
    {ctx : ScriptContext} (sane : SaneFragment ctx) :
    satisfactionOpsWithinLimit ctx sane.checked.fragment = true ∧
      satisfactionStackWithinLimit ctx sane.checked.fragment = true := by
  have limits := sane.withinResourceLimits
  unfold WithinResourceLimits resourceLimitsSatisfied at limits
  have outer := Bool.and_eq_true_iff.mp limits
  have inner := Bool.and_eq_true_iff.mp outer.1
  exact ⟨inner.2, (Bool.and_eq_true_iff.mp outer.2).1⟩

/-- The fold-based non-push opcode count as a per-element sum. -/
theorem nonPushOpCount_eq_map_sum (script : Script) :
    nonPushOpCount script = (script.map fun element =>
      if isNonPushElement element then 1 else 0).sum := by
  suffices ∀ acc, script.foldl (fun count element =>
      if isNonPushElement element then count + 1 else count) acc =
      acc + (script.map fun element =>
        if isNonPushElement element then 1 else 0).sum by
    simpa [nonPushOpCount] using this 0
  induction script with
  | nil => simp
  | cons head tail inner =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [inner (if isNonPushElement head then acc + 1 else acc)]
      cases isNonPushElement head <;> simp <;> omega

/-- One element contributes its non-push indicator to the count. -/
theorem nonPushOpCount_cons (element : ScriptElement) (rest : Script) :
    nonPushOpCount (element :: rest) =
      (if isNonPushElement element then 1 else 0) + nonPushOpCount rest := by
  simp [nonPushOpCount_eq_map_sum]

/-- Context-allowed scripts contain only opcodes and pushes, so the static
    non-push opcode count equals the runtime's executed operation charge. -/
theorem nonPushOpCount_eq_executedOpCount_of_allowed {ctx : ScriptContext} :
    ∀ {script : Script}, ScriptAllowed ctx script →
      nonPushOpCount script = executedOpCount script := by
  intro script allowed
  induction script with
  | nil => rfl
  | cons element rest ih =>
      simp only [ScriptAllowed] at allowed
      rw [nonPushOpCount_cons, executedOpCount_cons, ih allowed.2]
      cases element <;> simp_all [ScriptElementAllowed, isNonPushElement,
        ScriptElement.executedOpCharge]

end LeanMiniscript.Properties

namespace LeanMiniscript.Miniscript.SaneFragment

open LeanMiniscript.Properties
open LeanMiniscript.Script

/-- A sane fragment compiles to no `illegalOpcode`. -/
theorem legal [PrimitiveModel] {ctx : ScriptContext} (sane : SaneFragment ctx) :
    ∀ element ∈ sane.compile, element.isIllegalOpcode = false :=
  ScriptAllowed.legal (compileChecked_scriptAllowed sane.checked)

/-- A generated witness for a sane P2WSH fragment has at most the standard
    number of initial witness items. -/
theorem p2wsh_satisfyFinal_witness_length_le
    (sane : SaneFragment .p2wsh) {env : SatEnv} {witness : Witness}
    (generated : satisfyFinal sane.checked.fragment env = some witness) :
    witness.length ≤ MAX_STANDARD_P2WSH_STACK_ITEMS := by
  obtain ⟨limit, limitEq, witnessLe⟩ :=
    sane.satisfyFinal_length_le_maxSatisfactionInitialStack generated
  have stackWithin := (resourceLimitComponents sane).2
  simp only [satisfactionStackWithinLimit] at stackWithin
  rw [limitEq] at stackWithin
  have limitLe : limit ≤ Int.ofNat MAX_STANDARD_P2WSH_STACK_ITEMS :=
    of_decide_eq_true stackWithin
  exact Int.ofNat_le.mp (Int.le_trans witnessLe limitLe)

section

variable [PrimitiveModel]

/-- A generated execution for a sane P2WSH fragment respects the standard
    witness-item limit and the consensus static-plus-multisig opcode limit. -/
theorem p2wsh_satisfyFinal_executionLimits
    (sane : SaneFragment .p2wsh) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags}
    (sound : env.Sound)
    (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .p2wsh env.txCtx)
    (modeled : ModeledContextFlags .p2wsh flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness) :
    ∃ result resources,
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources ∧
      castToBool result = true ∧
      witness.length ≤ MAX_STANDARD_P2WSH_STACK_ITEMS ∧
      nonPushOpCount sane.compile +
          resources.executedMultiSigKeys ≤ MAX_OPS_PER_SCRIPT := by
  obtain ⟨result, resources, stackLimit, dynamicLimit, evaluated, truth,
      stackEq, dynamicEq, peakLe, dynamicLe⟩ :=
    satisfyFinal_evalResources_le sane.validMiniscript sound encodings version
      modeled generated
  have opsWithin := (LeanMiniscript.Properties.resourceLimitComponents sane).1
  simp only [satisfactionOpsWithinLimit, maxSatisfactionOpCount_eq_compile,
    dynamicEq, Option.map_some] at opsWithin
  have summaryCharge :
      nonPushOpCount (LeanMiniscript.Miniscript.compile sane.checked.fragment) +
          dynamicLimit ≤ MAX_OPS_PER_SCRIPT :=
    of_decide_eq_true opsWithin
  have actualCharge :
      nonPushOpCount sane.compile +
          resources.executedMultiSigKeys ≤ MAX_OPS_PER_SCRIPT := by
    simpa [SaneFragment.compile, compileChecked] using
      (show
        nonPushOpCount
              (LeanMiniscript.Miniscript.compile sane.checked.fragment) +
            resources.executedMultiSigKeys ≤ MAX_OPS_PER_SCRIPT by
        omega)
  have evaluatedSane :
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources := by
    simpa [SaneFragment.compile, compileChecked] using evaluated
  exact ⟨result, resources, evaluatedSane, truth,
    sane.p2wsh_satisfyFinal_witness_length_le generated, actualCharge⟩

/-- A generated execution for a sane P2WSH fragment never exceeds the
    consensus combined main/alternate-stack limit. -/
theorem p2wsh_satisfyFinal_executionStack_le
    (sane : SaneFragment .p2wsh) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags}
    (sound : env.Sound)
    (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .p2wsh env.txCtx)
    (modeled : ModeledContextFlags .p2wsh flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness) :
    ∃ result resources,
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources ∧
      castToBool result = true ∧
      resources.peakStackItems ≤ MAX_STACK_SIZE := by
  obtain ⟨result, resources, observed, truth, _, operations⟩ :=
    sane.p2wsh_satisfyFinal_executionLimits sound encodings version modeled generated
  have peak := observed.peakStackItems_le_final_add_operations
  have opsEq := LeanMiniscript.Properties.nonPushOpCount_eq_executedOpCount_of_allowed
    (compileChecked_scriptAllowed sane.checked)
  change nonPushOpCount sane.compile = executedOpCount sane.compile at opsEq
  rw [← opsEq] at peak
  simp only [List.length_cons, List.length_nil] at peak
  exact ⟨result, resources, observed, truth, by
    unfold MAX_OPS_PER_SCRIPT at operations
    unfold MAX_STACK_SIZE maxStackSize
    omega⟩

/-- A generated sane P2WSH satisfaction completes under the witness-v0 runtime
    limits with an empty validation-weight budget, leaving one truthy element.
    Witness v0 debits no signature weight, and the sane-fragment operation
    bound covers the executed path: static non-push opcodes plus the executed
    multisignature keys, which is how both Core and the runtime count. -/
theorem p2wsh_satisfyFinal_runtime_complete_witness
    (sane : SaneFragment .p2wsh) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .p2wsh env.txCtx)
    (modeled : ModeledContextFlags .p2wsh flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack [] flags env.txCtx 0 =
        .success [top] [] remaining ∧
      castToBool top = true := by
  obtain ⟨top, resources, observed, truth, _, opsLe⟩ :=
    sane.p2wsh_satisfyFinal_executionLimits sound encodings version modeled generated
  obtain ⟨peakTop, peakResources, peakRun, _, peak⟩ :=
    sane.p2wsh_satisfyFinal_executionStack_le sound encodings version modeled generated
  have sameResources := peakRun.resources_unique observed
  rw [sameResources] at peak
  have nontap : env.txCtx.sigVersion ≠ .tapscript := by
    have sigVersionEq : env.txCtx.sigVersion = .witnessV0 := version
    rw [sigVersionEq]
    decide
  have opsEq : nonPushOpCount sane.compile = executedOpCount sane.compile :=
    LeanMiniscript.Properties.nonPushOpCount_eq_executedOpCount_of_allowed
      (compileChecked_scriptAllowed sane.checked)
  have weightZero : resources.signatureWeight = 0 :=
    observed.signatureWeight_eq_zero_of_nontap nontap
  obtain ⟨remaining, completed, _⟩ := observed.runtime_complete_executed agreement nontap
    pushes sane.legal peak
    (by rw [← opsEq]
        have maxOpsEq : MAX_OPS_PER_SCRIPT = maxOpsPerScript := rfl
        omega)
    0 (by simp [weightZero])
  exact ⟨top, remaining, completed, truth⟩

/-- Ordinary generated P2WSH satisfaction completes with a truthy singleton. The
    checked satisfaction path bounds the static plus dynamic opcode charge;
    the same observation then bounds both the initial and peak stack sizes. -/
theorem p2wsh_satisfy_runtime_complete_witness
    (sane : SaneFragment .p2wsh) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .p2wsh env.txCtx)
    (modeled : ModeledContextFlags .p2wsh flags)
    (generated : satisfy sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack [] flags env.txCtx 0 =
        .success [top] [] remaining ∧
      castToBool top = true ∧ witness.length ≤ maxStackSize := by
  obtain ⟨top, resources, stackLimit, dynamicLimit, observed, truth,
      _, dynamicEq, _, dynamicLe⟩ :=
    satisfy_evalResources_le sane.validMiniscript sound encodings version modeled generated
  have opsWithin := (resourceLimitComponents sane).1
  simp only [satisfactionOpsWithinLimit, maxSatisfactionOpCount_eq_compile,
    dynamicEq, Option.map_some] at opsWithin
  have opsLe : nonPushOpCount sane.compile + resources.executedMultiSigKeys ≤
      MAX_OPS_PER_SCRIPT := by
    have summary := of_decide_eq_true opsWithin
    change nonPushOpCount (LeanMiniscript.Miniscript.compile sane.checked.fragment) +
      resources.executedMultiSigKeys ≤ MAX_OPS_PER_SCRIPT
    omega
  have observedSane : EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
      [top] [] resources := observed
  have opsEq : nonPushOpCount sane.compile = executedOpCount sane.compile :=
    nonPushOpCount_eq_executedOpCount_of_allowed
      (compileChecked_scriptAllowed sane.checked)
  have peak : resources.peakStackItems ≤ maxStackSize := by
    have bound := observedSane.peakStackItems_le_final_add_operations
    rw [← opsEq] at bound
    simp only [List.length_cons, List.length_nil] at bound
    unfold MAX_OPS_PER_SCRIPT at opsLe
    unfold maxStackSize
    omega
  have nontap : env.txCtx.sigVersion ≠ .tapscript := by
    have sigVersionEq : env.txCtx.sigVersion = .witnessV0 := version
    rw [sigVersionEq]
    decide
  have weightZero := observedSane.signatureWeight_eq_zero_of_nontap nontap
  obtain ⟨remaining, completed, _⟩ := observedSane.runtime_complete_executed agreement nontap
    pushes sane.legal peak
    (by rw [← opsEq]; exact opsLe)
    0 (by simp [weightZero])
  refine ⟨top, remaining, completed, truth, ?_⟩
  simpa [Witness.toInitialStack] using Nat.le_trans observedSane.initial_le_peak peak

/-- Generated P2WSH dissatisfaction completes with a false singleton. The
    checked dissatisfaction path bounds the static plus dynamic opcode charge;
    the same observation then bounds both the initial and peak stack sizes. -/
theorem p2wsh_dissatisfy_runtime_complete_witness
    (sane : SaneFragment .p2wsh) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .p2wsh env.txCtx)
    (modeled : ModeledContextFlags .p2wsh flags)
    (generated : dissatisfy sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack [] flags env.txCtx 0 =
        .success [top] [] remaining ∧
      castToBool top = false ∧ witness.length ≤ maxStackSize := by
  obtain ⟨top, resources, stackLimit, dynamicLimit, observed, truth,
      _, dynamicEq, _, dynamicLe⟩ :=
    dissatisfy_evalResources_le sane.validMiniscript sound encodings version modeled generated
  have limits := sane.withinResourceLimits
  simp only [WithinResourceLimits, resourceLimitsSatisfied, Bool.and_eq_true] at limits
  have opsWithin := limits.2.2.1
  simp only [dissatisfactionOpsWithinLimit, dynamicEq] at opsWithin
  have opsLe : nonPushOpCount sane.compile + resources.executedMultiSigKeys ≤
      MAX_OPS_PER_SCRIPT := by
    have summary := of_decide_eq_true opsWithin
    rw [← nonPushOpCount_compileForResourceAnalysis] at summary
    change nonPushOpCount (LeanMiniscript.Miniscript.compile sane.checked.fragment) +
      resources.executedMultiSigKeys ≤ MAX_OPS_PER_SCRIPT
    omega
  have observedSane : EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
      [top] [] resources := observed
  have opsEq : nonPushOpCount sane.compile = executedOpCount sane.compile :=
    nonPushOpCount_eq_executedOpCount_of_allowed
      (compileChecked_scriptAllowed sane.checked)
  have peak : resources.peakStackItems ≤ maxStackSize := by
    have bound := observedSane.peakStackItems_le_final_add_operations
    rw [← opsEq] at bound
    simp only [List.length_cons, List.length_nil] at bound
    unfold MAX_OPS_PER_SCRIPT at opsLe
    unfold maxStackSize
    omega
  have nontap : env.txCtx.sigVersion ≠ .tapscript := by
    have sigVersionEq : env.txCtx.sigVersion = .witnessV0 := version
    rw [sigVersionEq]
    decide
  have weightZero := observedSane.signatureWeight_eq_zero_of_nontap nontap
  obtain ⟨remaining, completed, _⟩ := observedSane.runtime_complete_executed agreement nontap
    pushes sane.legal peak
    (by rw [← opsEq]; exact opsLe)
    0 (by simp [weightZero])
  refine ⟨top, remaining, completed, truth, ?_⟩
  simpa [Witness.toInitialStack] using Nat.le_trans observedSane.initial_le_peak peak

/-- A generated execution for a sane Tapscript fragment never exceeds the
    consensus combined main/alternate-stack limit. -/
theorem tapscript_satisfy_executionStack_le
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags}
    (sound : env.Sound)
    (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : satisfy sane.checked.fragment env = some witness) :
    ∃ result resources,
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources ∧
      castToBool result = true ∧
      resources.peakStackItems ≤ MAX_STACK_SIZE := by
  obtain ⟨result, resources, stackLimit, dynamicLimit, evaluated, truth,
      stackEq, dynamicEq, peakLe, dynamicLe⟩ :=
    satisfy_evalResources_le sane.validMiniscript sound encodings version
      modeled generated
  have stackWithin := (LeanMiniscript.Properties.resourceLimitComponents sane).2
  simp only [satisfactionStackWithinLimit, maxSatisfactionExecutionStack,
    stackEq, Option.map_some] at stackWithin
  have summaryPeak :
      stackLimit.exec + 1 ≤ Int.ofNat MAX_STACK_SIZE :=
    of_decide_eq_true stackWithin
  have evaluatedSane :
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources := by
    simpa [SaneFragment.compile, compileChecked] using evaluated
  exact ⟨result, resources, evaluatedSane, truth,
    Int.ofNat_le.mp (Int.le_trans peakLe summaryPeak)⟩

end

/-- A generated execution for a sane Tapscript fragment never exceeds the
    consensus combined main/alternate-stack limit. -/
theorem tapscript_satisfyFinal_executionStack_le
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags}
    (sound : env.Sound)
    (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness) :
    ∃ result resources,
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources ∧
      castToBool result = true ∧
      resources.peakStackItems ≤ MAX_STACK_SIZE := by
  exact sane.tapscript_satisfy_executionStack_le sound encodings version modeled
    (satisfyFinal_some_satisfy generated)

/-- A generated sane satisfaction completes when the budget covers an exact
resource observation. Sane-fragment correctness supplies the stack limit and
truthy singleton; uniqueness transfers them to the supplied observation. -/
theorem tapscript_satisfyFinal_runtime_complete_exact
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    {top : StackElement} {resources : ExecutionResources}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness)
    (observed : EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
      [top] [] resources)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize)
    (weight : Nat) (budget : resources.signatureWeight ≤ weight) :
    ∃ remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack []
        flags env.txCtx weight = .success [top] [] remaining ∧
      castToBool top = true ∧ witness.length ≤ maxStackSize ∧
      remaining + resources.signatureWeight = weight := by
  obtain ⟨generatedTop, generatedResources, generatedRun, truth, peak⟩ :=
    sane.tapscript_satisfyFinal_executionStack_le sound encodings version modeled generated
  have sameResources := observed.resources_unique generatedRun
  have sameResult := Eval.result_unique observed.toEval generatedRun.toEval
  have topEq : top = generatedTop := by simpa using (ExecResult.success.inj sameResult).1
  rw [← sameResources] at peak
  obtain ⟨remaining, completed, spent⟩ :=
    observed.runtime_complete_exact agreement pushes sane.legal peak (.inl version) weight budget
  refine ⟨remaining, completed, topEq ▸ truth, ?_, spent⟩
  simpa [Witness.toInitialStack, MAX_STACK_SIZE] using Nat.le_trans observed.initial_le_peak peak

/-- A sane generated Tapscript satisfaction completes with the budget computed
from its full serialized witness. The generated contract supplies the active
debit bound; serialization supplies enough budget for those argument bytes. -/
theorem tapscript_satisfy_runtime_complete_witness [PrimitiveModel]
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness fullWitness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : satisfy sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize)
    (included : witness.Sublist fullWitness) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack [] flags env.txCtx
        (initialValidationWeight fullWitness) = .success [top] [] remaining ∧
      castToBool top = true ∧ witness.length ≤ maxStackSize := by
  obtain ⟨top, resources, observed, truth, peak⟩ :=
    sane.tapscript_satisfy_executionStack_le sound encodings version modeled generated
  have funded := satisfy_signatureWeight_le_payload sane.validMiniscript sound encodings
    version modeled generated observed
  obtain ⟨remaining, completed, _⟩ := runtime_complete_of_witness_funding agreement
    observed pushes sane.legal peak (.inl version) included funded
  refine ⟨top, remaining, completed, truth, ?_⟩
  simpa [Witness.toInitialStack, MAX_STACK_SIZE] using Nat.le_trans observed.initial_le_peak peak

/-- A sane generated Tapscript satisfaction completes with the budget computed
from its full serialized witness. The generated contract supplies the active
debit bound; serialization supplies enough budget for those argument bytes. -/
theorem tapscript_satisfyFinal_runtime_complete_witness [PrimitiveModel]
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness fullWitness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize)
    (included : witness.Sublist fullWitness) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack [] flags env.txCtx
        (initialValidationWeight fullWitness) = .success [top] [] remaining ∧
      castToBool top = true ∧ witness.length ≤ maxStackSize := by
  exact sane.tapscript_satisfy_runtime_complete_witness sound encodings version modeled
    (satisfyFinal_some_satisfy generated) agreement pushes included

/-- A sane Tapscript satisfaction completes with a truthy singleton under
source push bounds and a static signature budget. The sane-fragment stack
summary supplies both the runtime peak and the initial witness-count bound. -/
theorem tapscript_satisfyFinal_runtime_complete
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound)
    (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : satisfyFinal sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize)
    (weight : Nat) (budget : staticValidationWeight sane.compile ≤ weight) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack []
        flags env.txCtx weight = .success [top] [] remaining ∧
      castToBool top = true ∧ witness.length ≤ maxStackSize ∧
      weight ≤ remaining + staticValidationWeight sane.compile := by
  obtain ⟨top, resources, observed, truth, peak⟩ :=
    sane.tapscript_satisfyFinal_executionStack_le sound encodings version modeled generated
  obtain ⟨remaining, completed, spent⟩ :=
    observed.runtime_complete agreement pushes sane.legal peak (.inl version) weight budget
  refine ⟨top, remaining, completed, truth, ?_, spent⟩
  simpa [Witness.toInitialStack, MAX_STACK_SIZE] using Nat.le_trans observed.initial_le_peak peak

/-- A generated execution for a sane Tapscript fragment never exceeds the
    consensus combined main/alternate-stack limit. -/
theorem tapscript_dissatisfy_executionStack_le [PrimitiveModel]
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness : Witness}
    {flags : ScriptFlags}
    (sound : env.Sound)
    (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : dissatisfy sane.checked.fragment env = some witness) :
    ∃ result resources,
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources ∧
      castToBool result = false ∧
      resources.peakStackItems ≤ MAX_STACK_SIZE := by
  obtain ⟨result, resources, stackLimit, dynamicLimit, evaluated, truth,
      stackEq, dynamicEq, peakLe, dynamicLe⟩ :=
    dissatisfy_evalResources_le sane.validMiniscript sound encodings version
      modeled generated
  have limits := sane.withinResourceLimits
  simp only [WithinResourceLimits, resourceLimitsSatisfied, Bool.and_eq_true] at limits
  have stackWithin := limits.2.2.2
  simp only [dissatisfactionStackWithinLimit, maxDissatisfactionExecutionStack,
    stackEq, Option.map_some] at stackWithin
  have summaryPeak :
      stackLimit.exec + 1 ≤ Int.ofNat MAX_STACK_SIZE :=
    of_decide_eq_true stackWithin
  have evaluatedSane :
      EvalResources sane.compile witness.toInitialStack [] flags env.txCtx
        [result] [] resources := by
    simpa [SaneFragment.compile, compileChecked] using evaluated
  exact ⟨result, resources, evaluatedSane, truth,
    Int.ofNat_le.mp (Int.le_trans peakLe summaryPeak)⟩

/-- A generated sane Tapscript dissatisfaction completes with a false singleton.
    The checked path bounds both stacks, and its witness payload funds every
    active signature debit, including satisfied children on this path. -/
theorem tapscript_dissatisfy_runtime_complete_witness [PrimitiveModel]
    (sane : SaneFragment .tapscript) {env : SatEnv} {witness fullWitness : Witness}
    {flags : ScriptFlags} {oracle : CryptoOracle}
    (sound : env.Sound) (encodings : env.EncodingSound flags)
    (version : ModeledContextVersion .tapscript env.txCtx)
    (modeled : ModeledContextFlags .tapscript flags)
    (generated : dissatisfy sane.checked.fragment env = some witness)
    (agreement : oracle.RefinesModel)
    (pushes : ∀ element ∈ sane.compile, element.pushSize ≤ maxScriptElementSize)
    (included : witness.Sublist fullWitness) :
    ∃ top remaining,
      evaluateWithRuntimeLimits oracle sane.compile witness.toInitialStack [] flags env.txCtx
        (initialValidationWeight fullWitness) = .success [top] [] remaining ∧
      castToBool top = false ∧ witness.length ≤ maxStackSize := by
  obtain ⟨top, resources, observed, truth, peak⟩ :=
    sane.tapscript_dissatisfy_executionStack_le sound encodings version modeled generated
  have funded := dissatisfy_signatureWeight_le_payload sane.validMiniscript sound encodings
    version modeled generated observed
  obtain ⟨remaining, completed, _⟩ := runtime_complete_of_witness_funding agreement
    observed pushes sane.legal peak (.inl version) included funded
  refine ⟨top, remaining, completed, truth, ?_⟩
  simpa [Witness.toInitialStack, MAX_STACK_SIZE] using Nat.le_trans observed.initial_le_peak peak

end LeanMiniscript.Miniscript.SaneFragment
