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

/-- Every generated threshold row runs the actual B child, W children,
OP_ADD instructions and final OP_EQUAL. The DP trace bounds each intermediate
sum by k for satisfaction and by zero for dissatisfaction. -/
theorem StaticRows.threshold {t root k x xs} {s : Spend t root}
    (allowed : fragmentAllowed (.thresh k (x :: xs)) = true)
    (head : StaticRows s x true) (children : ∀ y ∈ xs, StaticWRows s y) :
    StaticRows s (.thresh k (x :: xs)) true := by
  intro sat w gen
  have limits := allowed
  simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at limits
  have valid : candidateThresholdValid k (x :: xs).length :=
    ⟨by have := limits.1.1.1; omega, limits.1.1.2, ArithmeticScriptNatSafe.of_lt limits.1.2⟩
  have rows : Selected s.env (x :: xs) (if sat then k else 0) w.reverse := by
    cases sat
    · change (satisfactionCandidates (.thresh k (x :: xs)) s.env).dsat.usableWitness? = some w at gen
      rw [satisfactionCandidates_thresh_dsat _ _ _ valid] at gen
      obtain ⟨_, tr⟩ := CandidatePair.thresholdDissatisfaction_choiceTrace gen
      exact selected_of_trace tr _ rfl
    · change (satisfactionCandidates (.thresh k (x :: xs)) s.env).sat.usableWitness? = some w at gen
      rw [satisfactionCandidates_thresh_sat _ _ _ valid] at gen
      obtain ⟨_, tr⟩ := CandidatePair.thresholdSatisfaction_choiceTrace gen
      exact selected_of_trace tr _ rfl
  have cost : staticOpCount (.thresh k (x :: xs)) = staticOpCount x + tailOps xs + 1 := by
    change nonPushOpCount ((compileConcrete x ++ tailCode xs) ++ [.pushNum k, .op .OP_EQUAL]) = _
    rw [nonPushOpCount_append, nonPushOpCount_append]
    rfl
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
    rw [cost]
    exact ⟨by omega, h.weakenPeak (by omega)⟩

end LeanMiniscript.Miniscript.Legacy
