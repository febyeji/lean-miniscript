import LeanMiniscript.Extraction.LegacyNumericRowProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- W preserves its parent's operand alongside the child's Script number
in the stack order determined by a: or s:. -/
def NumericWRows {t root} (s : Spend t root) (f : CoreFragment) (mods : CorrectnessModifiers) (framed : Bool := false) : Prop :=
  ∀ sat : Bool, ∀ w, RowSelection framed w (generatedRow s.env f sat = some w) →
    ∃ top value extra, BooleanResultFacts top value sat mods s.flags.script ∧
      dynamicChargeBound (projectedDynamicOps f sat) extra ∧
      let ops := staticOpCount f + extra
      w.length ≤ ops ∧ ∀ saved : ByteArray, ∃ order : WStackOrder,
        BaseFrame s (compileConcrete f) (saved :: w.reverse) (order.outputs saved top) ops (3 * ops + 2)

theorem NumericWRows.unit {framed : Bool} {t root f mods} {s : Spend t root} (row : NumericWRows s f mods framed)
    (unit : mods.u = true) : DynamicWRows s f framed := by
  intro sat w gen
  obtain ⟨top, _, _, facts, charge, len, frame⟩ := row sat w gen
  rw [facts.eq_boolToElement_of_unit unit] at frame
  exact ⟨_, charge, len, frame⟩

theorem NumericWRows.alt {framed : Bool} {t root f mods} {s : Spend t root} (child : NumericRows s f mods framed) :
    NumericWRows s (.a f) mods framed := by
  intro sat w gen
  obtain ⟨top, value, d, facts, bound, len, run⟩ := child sat w gen
  refine ⟨top, value, d, facts, bound, ?_⟩
  dsimp only
  have cost : staticOpCount (.a f) + d = (staticOpCount f + d) + 2 := by
    change nonPushOpCount (([.op .OP_TOALTSTACK] ++ compileConcrete f) ++ [.op .OP_FROMALTSTACK]) + d = _
    simp only [nonPushOpCount_append]
    change 1 + staticOpCount f + 1 + d = _
    omega
  rw [cost]
  exact ⟨by omega, fun saved => ⟨.savedFirst, (run.alt saved).weakenPeak (by simp; omega)⟩⟩

theorem NumericWRows.swap {framed : Bool} {t root f mods} {s : Spend t root} (child : NumericRows s f mods framed)
    (one : ∀ sat : Bool, ∀ w, generatedRow s.env f sat = some w → w.length = 1) :
    NumericWRows s (.s f) mods framed := by
  intro sat w gen
  obtain ⟨top, value, d, facts, bound, len, run⟩ := child sat w gen
  refine ⟨top, value, d, facts, bound, ?_⟩
  dsimp only
  have cost : staticOpCount (.s f) + d = 1 + (staticOpCount f + d) := by
    rw [show staticOpCount (.s f) = 1 + staticOpCount f from nonPushOpCount_append [.op .OP_SWAP] _]
    omega
  rw [cost]
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (one sat w gen.generated)
  refine ⟨by simp, fun saved => ?_⟩
  change BaseFrame _ _ [arg] [top] _ _ at run
  exact ⟨.resultFirst, ((BaseFrame.swap s saved arg).append (run.suffix [saved])).weakenPeak (by simp)⟩

private theorem numericBooleanOp {t root} (s : Spend t root) (order : WStackOrder) (either sat : Bool)
    {x y vx vy a b mx my} (fx : BooleanResultFacts x vx a mx s.flags.script)
    (fy : BooleanResultFacts y vy b my s.flags.script) (bits : BooleanSelection either sat a b) :
    BaseFrame s [.op (if either then .OP_BOOLOR else .OP_BOOLAND)] (order.outputs x y) [boolToElement sat] 1 2 := by
  have h := fx.binaryDecoded fy order
  have combine : (if either then a || b else a && b) = sat ∧ (if either then b || a else b && a) = sat := by
    cases either <;> cases sat <;> cases a <;> cases b <;> simp_all [BooleanSelection]
  intro st active room fits
  cases order <;> cases either <;>
    simp_all [WStackOrder.outputs, WStackOrder.BinaryDecoded, runSegment, runtimeStep, chargeOperations,
      chargedOperationCount, opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures,
      runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags,
      prepareValidationWeight, evaluate, checkRuntimeStack, show s.context.sigVersion = .base from rfl,
      maxOpsPerScript, maxStackSize, maxScriptElementSize, Nat.not_lt.mpr fits,
      show ¬1000 < st.stack.length + 1 + st.altStack.length by omega,
      fx.nonzero, fy.nonzero, bind, Except.bind, Except.map, pure, Except.pure]

theorem NumericRows.boolean {framed : Bool} {t root x y mx my} {s : Spend t root} (either : Bool)
    (left : NumericRows s x mx framed) (right : NumericWRows s y my framed) :
    DynamicRows s (if either then .or_b x y else .and_b x y) true framed := by
  intro sat w gen
  obtain ⟨a, b, u, v, hu, hv, bits, rfl⟩ := booleanRows either sat gen.generated
  obtain ⟨topX, vx, dx, fx, bx, lu, hx⟩ := left a u (gen.first hu)
  obtain ⟨topY, vy, dy, fy, by', lv, child⟩ := right b v (gen.second hv)
  obtain ⟨order, hy⟩ := child topX
  have op := numericBooleanOp s order either sat fx fy bits
  have finish := ((hx.suffix v.reverse).append hy).append op
  refine ⟨dx + dy, ?_, ?_⟩
  · cases either <;> cases sat <;> cases a <;> cases b <;> simp [BooleanSelection] at bits
    all_goals first
      | exact dynamicChargeBound_sequential bx by'
      | exact dynamicChargeBound_choiceLeft (dynamicChargeBound_sequential bx by')
      | exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
  · have code : compileConcrete (if either then .or_b x y else .and_b x y) =
        (compileConcrete x ++ compileConcrete y) ++ [.op (if either then .OP_BOOLOR else .OP_BOOLAND)] := by
      cases either <;> rfl
    have cost : staticOpCount (if either then .or_b x y else .and_b x y) + (dx + dy) =
        (staticOpCount x + dx + (staticOpCount y + dy)) + 1 := by
      unfold staticOpCount
      rw [code, nonPushOpCount_append, nonPushOpCount_append]
      cases either <;> change _ + 1 + _ = _ <;> omega
    dsimp only
    rw [cost, code]
    simp only [Witness.combine, List.length_append, List.reverse_append]
    exact ⟨by omega, finish.weakenPeak (by simp; omega)⟩


end LeanMiniscript.Miniscript.Legacy
