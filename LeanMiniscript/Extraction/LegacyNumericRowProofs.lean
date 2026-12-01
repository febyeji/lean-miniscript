import LeanMiniscript.Extraction.LegacyDynamicBranchProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

variable {t : Target} {root : CoreFragment}

/-- Generated B children can leave any well-formed Script number. The u
modifier fixes its bytes on success, and a usable false row leaves OP_0. -/
def NumericRows (s : Spend t root) (f : CoreFragment) (mods : CorrectnessModifiers) (framed : Bool := false) : Prop :=
  ∀ sat : Bool, ∀ w, RowSelection framed w (generatedRow s.env f sat = some w) →
    ∃ top value extra, BooleanResultFacts top value sat mods s.flags.script ∧
      dynamicChargeBound (projectedDynamicOps f sat) extra ∧
      let ops := staticOpCount f + extra
      w.length ≤ ops ∧ BaseFrame s (compileConcrete f) w.reverse [top] ops (3 * ops + 1)

theorem DynamicRows.numeric {framed : Bool} {s : Spend t root} {f} (row : DynamicRows s f true framed) (mods) :
    NumericRows s f mods framed := by
  intro sat w gen
  obtain ⟨_, charge, len, frame⟩ := row sat w gen
  exact ⟨_, _, _, BooleanResultFacts.canonical sat mods _, charge, len, frame⟩

theorem NumericRows.unit {framed : Bool} {s : Spend t root} {f mods} (row : NumericRows s f mods framed) (unit : mods.u = true) :
    DynamicRows s f true framed := by
  intro sat w gen
  obtain ⟨_, _, _, facts, charge, len, frame⟩ := row sat w gen
  rw [facts.eq_boolToElement_of_unit unit] at frame
  exact ⟨_, charge, len, frame⟩

abbrev lockFragment (relative : Bool) (n : Nat) : CoreFragment :=
  if relative then .older n else .after n

theorem NumericRows.timelock (s : Spend t root) (run : Run s) (relative : Bool) (n : Nat)
    (allowed : fragmentAllowed (lockFragment relative n) = true) :
    NumericRows s (lockFragment relative n) {z := true} := by
  intro sat w gen
  have valid : validTimelockArg n := by
    cases relative <;> simpa [lockFragment, fragmentAllowed, validTimelockArg] using allowed
  have lock := TimelockExecutionFacts.of_validTimelockArg (flags := s.flags.script) valid
  have selected : sat = true ∧ w = [] ∧
      (if relative then sequenceSatisfied n s.context else locktimeSatisfied n s.context) = true := by
    rw [← run.transaction]
    cases relative <;> cases sat <;> simp_all [generatedRow, lockFragment] <;> contradiction
  obtain ⟨rfl, rfl, ok⟩ := selected
  have small : (scriptNum n).size ≤ 65 := by
    apply compiled_push_bound allowed (.pushNum n)
    cases relative <;> simp [lockFragment, compileConcrete, compileWithKeyHash]
  have num := decodeScriptNum_scriptNat_of_lt (n := n) valid.2 s.flags.script.minimalData
  have nonzero : ((Int.ofNat n) != 0) = true := by have := valid.1; simp; omega
  refine ⟨scriptNat n, Int.ofNat n, 0, ⟨num, nonzero, lock.positive, by simp, by simp⟩, ⟨0, ?_, Nat.le_refl _⟩,
    Nat.zero_le _, ?_⟩
  · cases relative <;> rfl
  · intro st active room fits
    have decoded : decodeScriptNum (scriptNum n) s.flags.script.minimalData maxTimelockScriptNumBytes = _ := lock.decoded
    cases relative <;>
      change st.stack.length + st.altStack.length + 4 ≤ 1000 at room <;>
      change st.operationCount + 1 ≤ 201 at fits <;>
      simp_all [lockFragment, compileConcrete, compileWithKeyHash, runSegment, runtimeStep, chargeOperations,
        chargedOperationCount, opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures,
        runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags,
        prepareValidationWeight, evaluate, checkRuntimeStack, show s.context.sigVersion = .base from rfl,
        run.locktime.1, run.locktime.2, maxOpsPerScript, maxStackSize, maxScriptElementSize,
        show ¬520 < (scriptNum n).size by omega, show ¬1000 < st.stack.length + 1 + st.altStack.length by omega,
        Nat.not_lt.mpr fits, show ¬(n : Int) < 0 by omega, scriptNat, bind, Except.bind, Except.map, pure, Except.pure] <;> rfl

theorem BaseFrame.nonzero (s : Spend t root) {top value sat mods}
    (facts : BooleanResultFacts top value sat mods s.flags.script) :
    BaseFrame s [.op .OP_0NOTEQUAL] [top] [boolToElement sat] 1 1 := by
  intro st active room fits
  simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
    show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, facts.decoded,
    facts.nonzero, Nat.not_lt.mpr fits, show ¬1000 < st.stack.length + 1 + st.altStack.length by omega,
    bind, Except.bind, Except.map, pure, Except.pure]

theorem NumericRows.normalize {framed : Bool} {s : Spend t root} {f mods} (child : NumericRows s f mods framed) :
    DynamicRows s (.n f) true framed := by
  intro sat w gen
  have row : generatedRow s.env f sat = some w := by cases sat <;> exact gen.generated
  obtain ⟨top, value, extra, facts, charge, len, frame⟩ := child sat w (gen.reuse row)
  have cost : staticOpCount (.n f) = staticOpCount f + 1 := nonPushOpCount_append _ [.op .OP_0NOTEQUAL]
  refine ⟨extra, charge, ?_⟩
  dsimp only
  rw [cost, Nat.add_right_comm]
  exact ⟨by omega, (frame.append (BaseFrame.nonzero s facts)).weakenPeak (by omega)⟩

/-- An and_v guard consumes its arguments before the B child leaves its
actual number on the stack. The type of and_v inherits the child's u. -/
theorem NumericRows.andV {framed : Bool} {s : Spend t root} {x y mx my} (guard : DynamicRows s x false framed)
    (child : NumericRows s y my framed) (unit : mx.u = true → my.u = true) : NumericRows s (.and_v x y) mx framed := by
  intro sat w gen
  obtain ⟨u, v, hu, hv, rfl⟩ := andVRows sat gen.generated
  obtain ⟨dx, bx, lu, hx⟩ := guard true u (gen.first hu)
  obtain ⟨top, value, dy, facts, by', lv, hy⟩ := child sat v (gen.second hv)
  refine ⟨top, value, dx + dy, facts.monoUnit unit, ?_, ?_⟩
  · cases sat <;> exact dynamicChargeBound_sequential bx by'
  · dsimp only
    rw [show staticOpCount (.and_v x y) = staticOpCount x + staticOpCount y from nonPushOpCount_append _ _]
    rw [show staticOpCount x + staticOpCount y + (dx + dy) = (staticOpCount x + dx) + (staticOpCount y + dy) by omega]
    simp only [Witness.combine, List.reverse_append, List.length_append]
    exact ⟨by omega, (hx.andV hy).weakenPeak (by simp; omega)⟩

theorem NumericRows.andor {framed : Bool} {s : Spend t root} {x y z my mz mods}
    (members : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (guard : DynamicRows s x true framed) (left : NumericRows s y my framed) (right : NumericRows s z mz framed)
    (uy : mods.u = true → my.u = true) (uz : mods.u = true → mz.u = true) :
    NumericRows s (.andor x y z) mods framed := by
  intro sat w gen
  obtain ⟨bit, u, v, hu, hv, rfl⟩ := andorRows sat gen.generated
  obtain ⟨dx, bx, lu, hx⟩ := guard bit u (gen.first hu)
  have child : NumericRows s (if bit then y else z) (if bit then my else mz) framed := by cases bit <;> assumption
  obtain ⟨top, value, dy, facts, by', lv, hy⟩ := child sat v (gen.second hv)
  have step := BaseFrame.andor bit members (show castToBool (boolToElement bit) = bit by cases bit <;> rfl) hx hy
  refine ⟨top, value, dx + dy, facts.monoUnit (by cases bit <;> assumption), ?_, ?_⟩
  · cases bit <;> cases sat <;>
      first | exact dynamicChargeBound_choiceLeft (dynamicChargeBound_sequential bx by')
            | exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
  · dsimp only
    rw [andorCount]
    simp only [Witness.combine, List.reverse_append, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at *
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> refine ⟨by omega, ?_⟩
    all_goals
      convert step.weakenPeak (q := 3 * (staticOpCount x + staticOpCount y + staticOpCount z + 3 + (dx + dy)) + 1)
        (by omega) using 1
      dsimp only [staticOpCount]
      omega

theorem NumericRows.orD {framed : Bool} {s : Spend t root} {x y my mods}
    (members : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root)
    (guard : DynamicRows s x true framed) (right : NumericRows s y my framed) (unit : mods.u = true → my.u = true) :
    NumericRows s (.or_d x y) mods framed := by
  intro sat w gen
  have cost : staticOpCount (.or_d x y) = staticOpCount x + 2 + staticOpCount y + 1 := shortCircuitCount true x y
  rcases shortCircuitRows true sat gen.generated with ⟨rfl, hg⟩ | ⟨u, v, hu, hv, rfl⟩
  · obtain ⟨d, charge, len, frame⟩ := guard true w (gen.reuse hg)
    refine ⟨_, _, d, BooleanResultFacts.canonical true mods _, dynamicChargeBound_choiceLeft charge, ?_⟩
    dsimp only
    rw [cost]
    have step := BaseFrame.shortLeft true members (by rfl) frame
    simp only [↓reduceIte] at step
    rw [show staticOpCount x + d + 2 + staticOpCount y + 1 = staticOpCount x + 2 + staticOpCount y + 1 + d by omega] at step
    exact ⟨by omega, step.weakenPeak (by omega)⟩
  · obtain ⟨dx, bx, lu, hx⟩ := guard false u (gen.first hu)
    obtain ⟨top, value, dy, facts, by', lv, hy⟩ := right sat v (gen.second hv)
    refine ⟨top, value, dx + dy, facts.monoUnit unit, ?_, ?_⟩
    · cases sat
      · exact dynamicChargeBound_sequential bx by'
      · exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
    · have step := BaseFrame.shortRight true (by rfl) hx hy
      dsimp only
      rw [cost]
      simp only [Witness.combine, List.reverse_append, List.length_append, List.length_reverse,
        List.length_cons, List.length_nil, ↓reduceIte] at *
      rw [show staticOpCount x + dx + 2 + (staticOpCount y + dy) + 1 =
          staticOpCount x + 2 + staticOpCount y + 1 + (dx + dy) by omega] at step
      exact ⟨by omega, step.weakenPeak (by omega)⟩

theorem NumericRows.verdict {framed : Bool} {f mods} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (rows : NumericRows s f mods framed) (sat : Bool) {w} (fr : s.Framed w) (gen : generatedRow s.env f sat = some w) :
    s.verdict key w = if sat then .ok () else .error (.script .evalFalse) := by
  have small : w.ItemsBounded := by
    intro item mem
    apply (fr.1.items item ?_).1
    cases t <;> simp [Target.arguments, mem]
  obtain ⟨_, _, _, facts, charge, _, frame⟩ := rows sat w (rowSelection_iff.mpr ⟨gen, fun _ => small⟩)
  exact generated_frame_verdict s run key sat fr facts.truth charge frame

end LeanMiniscript.Miniscript.Legacy
