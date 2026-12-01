import LeanMiniscript.Extraction.LegacyBooleanProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- A W row protects the accumulator. The wrapper determines its position
relative to the returned Boolean. Both orders feed OP_ADD. -/
def StaticWRows {t root} (s : Spend t root) (f : CoreFragment) : Prop :=
  ∀ sat : Bool, ∀ w, (if sat then satisfy f s.env else dissatisfy f s.env) = some w →
    w.length ≤ staticOpCount f ∧ ∀ saved : ByteArray, ∃ order : WStackOrder,
      BaseFrame s (compileConcrete f) (saved :: w.reverse) (order.outputs saved (boolToElement sat))
        (staticOpCount f) (2 * staticOpCount f + 1)

theorem StaticWRows.alt {t root f} {s : Spend t root} (child : StaticRows s f true) :
    StaticWRows s (.a f) := by
  intro sat w gen
  obtain ⟨len, run⟩ := child sat w gen
  have cost : staticOpCount (.a f) = staticOpCount f + 2 := by
    change nonPushOpCount (([.op .OP_TOALTSTACK] ++ compileConcrete f) ++ [.op .OP_FROMALTSTACK]) = _
    simp only [nonPushOpCount_append]
    change 1 + staticOpCount f + 1 = _
    omega
  rw [cost]
  refine ⟨by omega, fun saved => ⟨.savedFirst, (run.alt saved).weakenPeak ?_⟩⟩
  simp only [List.length_reverse]
  omega

theorem BaseFrame.swap {t root} (s : Spend t root) (x y : ByteArray) :
    BaseFrame s [.op .OP_SWAP] [x,y] [y,x] 1 2 := by
  intro st active room fits
  simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
    executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
    evaluate, checkRuntimeStack, show s.context.sigVersion = .base from rfl, active,
    maxOpsPerScript, maxStackSize, maxScriptElementSize, Nat.not_lt.mpr fits,
    show ¬1000 < st.stack.length + 1 + 1 + st.altStack.length by omega, bind, Except.bind, Except.map, pure, Except.pure]

theorem StaticWRows.swap {t root f} {s : Spend t root} (child : StaticRows s f true)
    (one : ∀ sat : Bool, ∀ w, (if sat then satisfy f s.env else dissatisfy f s.env) = some w → w.length = 1) :
    StaticWRows s (.s f) := by
  intro sat w gen
  obtain ⟨len, run⟩ := child sat w gen
  have cost : staticOpCount (.s f) = 1 + staticOpCount f := nonPushOpCount_append [.op .OP_SWAP] (compileConcrete f)
  rw [cost]
  refine ⟨by omega, fun saved => ?_⟩
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (one sat w gen)
  change BaseFrame s (compileConcrete f) [arg] [boolToElement sat] _ _ at run
  exact ⟨.resultFirst, ((BaseFrame.swap s saved arg).append (run.suffix [saved])).weakenPeak (by simp; omega)⟩

/-- BASE executes the accumulator addition on either W output order. -/
theorem BaseFrame.addBit {t root} (s : Spend t root) (order : WStackOrder) (acc : Nat) (v : Bool)
    (small : acc < maxArithmeticScriptNatExclusive) :
    BaseFrame s [.op .OP_ADD] (order.outputs (scriptNat acc) (boolToElement v)) [scriptNat (acc + v.toNat)] 1 2 := by
  intro st active room fits
  have bit : boolToElement v = scriptNat v.toNat := by cases v <;> rfl
  have bitSmall : v.toNat < maxArithmeticScriptNatExclusive := by cases v <;> decide
  cases order <;>
    simp [WStackOrder.outputs, bit, runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
      ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
      ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
      show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, maxScriptElementSize,
      Nat.not_lt.mpr fits, show ¬1000 < st.stack.length + 1 + st.altStack.length by omega,
      decodeBinaryScriptNums, decodeScriptNum_scriptNat_of_lt small, decodeScriptNum_scriptNat_of_lt bitSmall,
      bind, Except.bind, Except.map, pure, Except.pure] <;> simp [scriptNat, Int.add_comm]

theorem BaseFrame.compareCount {t root} (s : Spend t root) (k n : Nat) (small : (scriptNat k).size ≤ 520) :
    BaseFrame s [.pushNum k, .op .OP_EQUAL] [scriptNat n] [boolToElement (decide (scriptNat k = scriptNat n))] 1 2 := by
  intro st active room fits
  change (scriptNum k).size ≤ 520 at small
  have ev (o : CryptoOracle) (ctx : TxContext) :
      evaluate o [.op .OP_EQUAL] (scriptNum (k : Int) :: scriptNat n :: st.stack) st.altStack s.flags.script ctx =
        .success (boolToElement (decide (scriptNat k = scriptNat n)) :: st.stack) st.altStack := by
    change evaluate _ _ (scriptNat k :: scriptNat n :: st.stack) _ _ _ = _
    by_cases eq : scriptNat k = scriptNat n <;> simp [evaluate, eq, boolToElement]
  simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount, ScriptCodeOracles.forStep,
    instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize,
    ScriptElement.underTimelockFlags, prepareValidationWeight, ev, evaluate, checkRuntimeStack,
    show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, maxScriptElementSize,
    Nat.not_lt.mpr fits, Nat.not_lt.mpr small, show ¬1000 < st.stack.length + 1 + 1 + st.altStack.length by omega,
    show ¬1000 < st.stack.length + 1 + st.altStack.length by omega, bind, Except.bind, Except.map, pure, Except.pure]

/-- Selected rows in source execution order. The stack index concatenates
the actual top-first argument frames, including empty or multi-item rows. -/
private inductive Selected (env : SatEnv) : List CoreFragment → Nat → Stack → Prop where
  | nil : Selected env [] 0 []
  | cons {x xs w total args} (b : Bool)
      (row : (if b then satisfy x env else dissatisfy x env) = some w) (tail : Selected env xs total args) :
      Selected env (x :: xs) (b.toNat + total) (w.reverse ++ args)

private theorem Selected.snoc {env xs total args x w} (rows : Selected env xs total args) (b : Bool)
    (row : (if b then satisfy x env else dissatisfy x env) = some w) :
    Selected env (xs ++ [x]) (total + b.toNat) (args ++ w.reverse) := by
  induction rows with
  | nil => simpa using Selected.cons b row (.nil : Selected env [] 0 [])
  | cons v h _ ih => simpa [Nat.add_assoc, List.append_assoc] using Selected.cons v h ih

private theorem selected_of_trace {env pairs total frames w} (tr : CandidatePair.ChoiceTrace pairs total frames w)
    (xs : List CoreFragment) (eq : xs.map (satisfactionCandidates · env) = pairs) :
    Selected env xs total w.reverse := by
  induction tr generalizing xs with
  | nil =>
    obtain rfl : xs = [] := by simpa using eq
    exact .nil
  | sat _ hit ih | dsat _ hit ih =>
    obtain ⟨ys, _, rfl, first, last⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨x, rfl, rfl⟩ := List.map_eq_singleton_iff.mp last
    first | simpa [Witness.combine] using (ih ys first).snoc true hit
          | simpa [Witness.combine] using (ih ys first).snoc false hit

private abbrev tailCode := compileThreshTailWithKeyHash concreteKeyHash
private abbrev tailOps (xs : List CoreFragment) := nonPushOpCount (tailCode xs)

private theorem tailCount (x : CoreFragment) (xs : List CoreFragment) :
    tailOps (x :: xs) = staticOpCount x + 1 + tailOps xs := by
  change nonPushOpCount ((compileConcrete x ++ [.op .OP_ADD]) ++ tailCode xs) = _
  rw [nonPushOpCount_append, nonPushOpCount_append]
  rfl

private theorem tailFrame {t root xs total args} {s : Spend t root} (rows : Selected s.env xs total args)
    (children : ∀ x ∈ xs, StaticWRows s x) (acc : Nat) (safe : acc + total < maxArithmeticScriptNatExclusive) :
    args.length ≤ tailOps xs ∧ BaseFrame s (tailCode xs) (scriptNat acc :: args) [scriptNat (acc + total)]
      (tailOps xs) (2 * tailOps xs + 1) := by
  induction rows generalizing acc with
  | nil =>
    refine ⟨Nat.zero_le _, ?_⟩
    intro st _ _ _
    simp [tailCode, tailOps, compileThreshTailWithKeyHash, nonPushOpCount, runSegment]
  | @cons x xs w n args b selected _ ih =>
    obtain ⟨len, child⟩ := children x (.head _) b w selected
    obtain ⟨order, step⟩ := child (scriptNat acc)
    obtain ⟨size, rest⟩ := ih (fun y m => children y (.tail _ m)) (acc + b.toNat) (by omega)
    have added := step.append (BaseFrame.addBit s order acc b (by omega))
    have combined := (added.suffix args).append rest
    rw [tailCount]
    refine ⟨by simp; omega, ?_⟩
    change BaseFrame s ((compileConcrete x ++ [.op .OP_ADD]) ++ tailCode xs)
      (scriptNat acc :: (w.reverse ++ args)) [scriptNat (acc + (b.toNat + n))] _ _
    rw [← Nat.add_assoc acc]
    exact combined.weakenPeak (by omega)

private theorem thresholdSelection {env k x xs w} (allowed : fragmentAllowed (.thresh k (x :: xs)) = true)
    (sat : Bool) (gen : generatedRow env (.thresh k (x :: xs)) sat = some w) :
    candidateThresholdValid k (x :: xs).length ∧ Selected env (x :: xs) (if sat then k else 0) w.reverse := by
  have limits := allowed
  simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at limits
  have valid : candidateThresholdValid k (x :: xs).length :=
    ⟨by have := limits.1.1.1; omega, limits.1.1.2, ArithmeticScriptNatSafe.of_lt limits.1.2⟩
  refine ⟨valid, ?_⟩
  cases sat
  · change (satisfactionCandidates (.thresh k (x :: xs)) env).dsat.usableWitness? = some w at gen
    rw [satisfactionCandidates_thresh_dsat _ _ _ valid] at gen
    obtain ⟨_, tr⟩ := CandidatePair.thresholdDissatisfaction_choiceTrace gen
    exact selected_of_trace tr _ rfl
  · change (satisfactionCandidates (.thresh k (x :: xs)) env).sat.usableWitness? = some w at gen
    rw [satisfactionCandidates_thresh_sat _ _ _ valid] at gen
    obtain ⟨_, tr⟩ := CandidatePair.thresholdSatisfaction_choiceTrace gen
    exact selected_of_trace tr _ rfl

private theorem thresholdCost (k : Nat) (x : CoreFragment) (xs : List CoreFragment) :
    staticOpCount (.thresh k (x :: xs)) = staticOpCount x + tailOps xs + 1 := by
  change nonPushOpCount ((compileConcrete x ++ tailCode xs) ++ [.pushNum k, .op .OP_EQUAL]) = _
  rw [nonPushOpCount_append, nonPushOpCount_append]
  rfl

theorem singletonThresholdRow {env k x w} (allowed : fragmentAllowed (.thresh k [x]) = true)
    (sat : Bool) (gen : generatedRow env (.thresh k [x]) sat = some w) :
    ∃ bit : Bool, generatedRow env x bit = some w := by
  obtain ⟨_, rows⟩ := thresholdSelection allowed sat gen
  generalize hw : w.reverse = stack at rows
  generalize hn : (if sat then k else 0) = n at rows
  cases rows with
  | cons bit row tail =>
    cases tail
    have eq := congrArg List.reverse hw
    simp only [List.reverse_reverse, List.append_nil] at eq
    exact ⟨bit, eq ▸ row⟩

/-- Every generated threshold row runs the actual B child, W children,
OP_ADD instructions and final OP_EQUAL. The DP trace bounds each intermediate
sum by k for satisfaction and by zero for dissatisfaction. -/
theorem StaticRows.threshold {t root k x xs} {s : Spend t root}
    (allowed : fragmentAllowed (.thresh k (x :: xs)) = true)
    (head : StaticRows s x true) (children : ∀ y ∈ xs, StaticWRows s y) :
    StaticRows s (.thresh k (x :: xs)) true := by
  intro sat w gen
  obtain ⟨valid, rows⟩ := thresholdSelection allowed sat gen
  have small := compiled_push_bound allowed (.pushNum k) (by simp [compileConcrete, compileWithKeyHash])
  obtain ⟨total, rows, count⟩ : ∃ total, Selected s.env (x :: xs) total w.reverse ∧ total = (if sat then k else 0) :=
    ⟨_, rows, rfl⟩
  generalize input : w.reverse = args at rows
  cases rows with
  | @cons _ _ u n args b first tail =>
    obtain ⟨ul, firstRun⟩ := head b u first
    have safe : b.toNat + n < maxArithmeticScriptNatExclusive := by
      rw [count]
      cases sat <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact valid.2.2.1 | decide
    obtain ⟨al, tailRun⟩ := tailFrame tail children b.toNat safe
    have value : boolToElement b = scriptNat b.toNat := by cases b <;> rfl
    rw [if_pos rfl, value] at firstRun
    have length := congrArg List.length input
    simp only [List.length_reverse, List.length_append] at length
    have test : decide (scriptNat k = scriptNat (b.toNat + n)) = sat := by
      rw [count]
      cases sat <;> simp [candidateThresholdValid_scriptNat_ne_zero valid]
    have finish := BaseFrame.compareCount s k (b.toNat + n) (Nat.le_trans small (by decide))
    rw [test] at finish
    have h := ((firstRun.suffix args).append tailRun).append finish
    change _ ≤ staticOpCount _ ∧ BaseFrame _ _ _ [boolToElement sat] (staticOpCount _) (2 * staticOpCount _)
    rw [thresholdCost]
    exact ⟨by omega, h.weakenPeak (by omega)⟩

/-- A W child charges the keys it actually checks and returns the saved
accumulator beside its Boolean, in the order set by its wrapper. -/
def DynamicWRows {t root} (s : Spend t root) (f : CoreFragment) (framed : Bool := false) : Prop :=
  ∀ sat : Bool, ∀ w, RowSelection framed w (generatedRow s.env f sat = some w) →
    ∃ extra, dynamicChargeBound (projectedDynamicOps f sat) extra ∧
      let ops := staticOpCount f + extra
      w.length ≤ ops ∧ ∀ saved : ByteArray, ∃ order : WStackOrder,
        BaseFrame s (compileConcrete f) (saved :: w.reverse) (order.outputs saved (boolToElement sat))
          ops (3 * ops + 2)

theorem DynamicWRows.alt {t root f} {s : Spend t root} (child : DynamicRows s f true) :
    DynamicWRows s (.a f) := by
  intro sat w gen
  obtain ⟨d, bound, len, run⟩ := child sat w gen
  refine ⟨d, bound, ?_⟩
  dsimp only
  have cost : staticOpCount (.a f) + d = (staticOpCount f + d) + 2 := by
    change nonPushOpCount (([.op .OP_TOALTSTACK] ++ compileConcrete f) ++ [.op .OP_FROMALTSTACK]) + d = _
    simp only [nonPushOpCount_append]
    change 1 + staticOpCount f + 1 + d = _
    omega
  rw [cost]
  exact ⟨by omega, fun saved => ⟨.savedFirst, (run.alt saved).weakenPeak (by simp; omega)⟩⟩

theorem DynamicWRows.swap {t root f} {s : Spend t root} (child : DynamicRows s f true)
    (one : ∀ sat : Bool, ∀ w, generatedRow s.env f sat = some w → w.length = 1) :
    DynamicWRows s (.s f) := by
  intro sat w gen
  obtain ⟨d, bound, len, run⟩ := child sat w gen
  refine ⟨d, bound, ?_⟩
  dsimp only
  have cost : staticOpCount (.s f) + d = 1 + (staticOpCount f + d) := by
    rw [show staticOpCount (.s f) = 1 + staticOpCount f from nonPushOpCount_append [.op .OP_SWAP] _]
    omega
  rw [cost]
  obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp (one sat w gen)
  refine ⟨by simp, fun saved => ?_⟩
  change BaseFrame _ _ [arg] [boolToElement sat] _ _ at run
  exact ⟨.resultFirst, ((BaseFrame.swap s saved arg).append (run.suffix [saved])).weakenPeak (by simp)⟩

open ResourceAnalysis

private theorem dynamicTail {framed : Bool} {t root xs total args} {s : Spend t root} (rows : Selected s.env xs total args)
    (small : framed = true → Witness.ItemsBounded args)
    (children : ∀ x ∈ xs, DynamicWRows s x framed) (acc : Nat) (safe : acc + total < maxArithmeticScriptNatExclusive) :
    ∃ extra,
      (∀ states prior, dynamicChargeBound (List.getD states acc none) prior →
        dynamicChargeBound ((opThresholdFold states (opPathBoundsList xs)).getD (acc + total) none) (prior + extra)) ∧
      let ops := tailOps xs + extra
      args.length ≤ ops ∧ BaseFrame s (tailCode xs) (scriptNat acc :: args) [scriptNat (acc + total)] ops (3 * ops + 2) := by
  induction rows generalizing acc with
  | nil =>
    refine ⟨0, fun states prior bound => by simpa [opPathBoundsList, opThresholdFold] using bound, Nat.zero_le _, ?_⟩
    intro st _ _ _
    simp [tailCode, tailOps, compileThreshTailWithKeyHash, nonPushOpCount, runSegment]
  | @cons x xs w n args b selected _ ih =>
    obtain ⟨dx, bx, len, child⟩ := children x (.head _) b w (rowSelection_iff.mpr
      ⟨selected, fun h item mem => (Witness.ItemsBounded.append.mp (small h)).1 item (List.mem_reverse.mpr mem)⟩)
    obtain ⟨order, step⟩ := child (scriptNat acc)
    obtain ⟨dt, propagate, al, rest⟩ := ih (fun h => (Witness.ItemsBounded.append.mp (small h)).2) (fun y mem => children y (.tail _ mem)) (acc + b.toNat) (by omega)
    refine ⟨dx + dt, ?_, ?_⟩
    · intro states prior bound
      simpa only [opPathBoundsList, opThresholdFold, Nat.add_assoc] using
        propagate (opThresholdStep states (opPathBounds x)) (prior + dx) (dynamicChargeBound_thresholdStep b bound bx)
    · dsimp only
      rw [tailCount]
      have h := (((step.append (BaseFrame.addBit s order acc b (by omega))).suffix args).append rest)
      have cost : (staticOpCount x + dx + 1) + (tailOps xs + dt) =
          staticOpCount x + 1 + tailOps xs + (dx + dt) := by omega
      rw [cost] at h
      refine ⟨by simp; omega, ?_⟩
      change BaseFrame s ((compileConcrete x ++ [.op .OP_ADD]) ++ tailCode xs)
        (scriptNat acc :: (w.reverse ++ args)) [scriptNat (acc + (b.toNat + n))] _ _
      rw [← Nat.add_assoc acc]
      exact h.weakenPeak (by omega)

/-- Advance the compiler's cost table and the BASE stack accumulator with
the same selected rows. A child adds its key charge on either projection. -/
theorem DynamicRows.threshold {framed : Bool} {t root k x xs} {s : Spend t root}
    (allowed : fragmentAllowed (.thresh k (x :: xs)) = true)
    (head : DynamicRows s x true framed) (children : ∀ y ∈ xs, DynamicWRows s y framed) :
    DynamicRows (framed := framed) s (.thresh k (x :: xs)) true := by
  intro sat w gen
  obtain ⟨valid, rows⟩ := thresholdSelection allowed sat gen.generated
  have small := compiled_push_bound allowed (.pushNum k) (by simp [compileConcrete, compileWithKeyHash])
  generalize count : (if sat then k else 0) = total at rows
  generalize input : w.reverse = stack at rows
  cases rows with
  | @cons _ _ u n args b first tail =>
    obtain ⟨dx, bx, ul, firstRun⟩ := head b u (rowSelection_iff.mpr
      ⟨first, fun flag item mem => (rowSelection_iff.mp gen).2 flag item
        (List.mem_reverse.mp (by rw [input]; exact List.mem_append_left args (List.mem_reverse.mpr mem)))⟩)
    have safe : b.toNat + n < maxArithmeticScriptNatExclusive := by
      rw [← count]
      cases sat <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> first | exact valid.2.2.1 | decide
    obtain ⟨dt, propagate, al, tailRun⟩ := dynamicTail tail
      (fun flag item mem => (rowSelection_iff.mp gen).2 flag item
        (List.mem_reverse.mp (by rw [input]; exact List.mem_append_right u.reverse mem))) children b.toNat safe
    have initial : dynamicChargeBound ([some 0].getD 0 none) 0 := ⟨0, rfl, Nat.zero_le _⟩
    have charged := propagate (opThresholdStep [some 0] (opPathBounds x)) dx
      (by simpa using dynamicChargeBound_thresholdStep b initial bx)
    have test : decide (scriptNat k = scriptNat (b.toNat + n)) = sat := by
      rw [← count]
      cases sat <;> simp [candidateThresholdValid_scriptNat_ne_zero valid]
    have value : boolToElement b = scriptNat b.toNat := by cases b <;> rfl
    change BaseFrame _ _ _ [boolToElement b] _ _ at firstRun
    rw [value] at firstRun
    have finish := BaseFrame.compareCount s k (b.toNat + n) (Nat.le_trans small (by decide))
    rw [test] at finish
    have h := ((firstRun.suffix args).append tailRun).append finish
    have cost : (staticOpCount x + dx + (tailOps xs + dt) + 1) =
        staticOpCount x + tailOps xs + 1 + (dx + dt) := by omega
    rw [cost] at h
    refine ⟨dx + dt, ?_, ?_⟩
    · rw [← count] at charged
      cases sat <;> exact charged
    · dsimp only
      rw [thresholdCost]
      have length := congrArg List.length input
      simp only [List.length_reverse, List.length_append] at length
      exact ⟨by omega, input ▸ h.weakenPeak (by omega)⟩

end LeanMiniscript.Miniscript.Legacy
