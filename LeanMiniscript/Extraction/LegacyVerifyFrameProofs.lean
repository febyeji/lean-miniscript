import LeanMiniscript.Extraction.LegacyNumericRowProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

private inductive FusedPair : ScriptElement → ScriptElement → Prop
  | equal : FusedPair (.op .OP_EQUAL) (.op .OP_EQUALVERIFY)
  | numEqual : FusedPair (.op .OP_NUMEQUAL) (.op .OP_NUMEQUALVERIFY)
  | sig : FusedPair (.op .OP_CHECKSIG) (.op .OP_CHECKSIGVERIFY)
  | multi : FusedPair (.op .OP_CHECKMULTISIG) (.op .OP_CHECKMULTISIGVERIFY)

private theorem fusedPair {a b} (h : verifyReplacement? a = some b) : FusedPair a b := by
  cases a <;> try contradiction
  rename_i op
  cases op <;> simp [verifyReplacement?] at h <;> subst b <;> constructor

private theorem FusedPair.evaluates {a b} (pair : FusedPair a b) (o : CryptoOracle)
    (stack alt : Stack) (flags : ScriptFlags) (ctx : TxContext) {top rest alt'}
    (ok : evaluate o [a] stack alt flags ctx = .success (top :: rest) alt') (truth : castToBool top = true) :
    evaluate o [b] stack alt flags ctx = .success rest alt' := by
  cases pair
  case multi =>
    cases h : decodeCheckMultiSigOperandsFor flags ctx stack with
    | error => simp [evaluate, h] at ok
    | ok args =>
      cases check : checkMultiSigFor o.checkSig flags ctx args.signatures args.pubkeys with
      | error => simp [evaluate, h, check] at ok
      | ok v =>
        cases v <;> cases dummy : checkMultiSigDummy flags args.dummy <;>
          by_cases null : nullFailSatisfied flags args.signatures <;> simp_all [evaluate]
        rw [← ok.1.1] at truth
        contradiction
  all_goals cases stack <;> (try solve | simp [evaluate] at ok)
  all_goals rename_i x xs
  all_goals cases xs <;> (try solve | simp [evaluate] at ok)
  case equal.cons.cons y ys =>
    by_cases eq : x = y <;> simp_all [evaluate]
    rw [← ok.1.1] at truth
    contradiction
  case sig.cons.cons y ys =>
    cases ck : checkSigWithEncoding o.checkSig o.checkSchnorrSig flags ctx y x with
    | error => simp [evaluate, ck] at ok
    | ok v =>
      cases v <;> simp_all [evaluate]
      rw [← ok.1.1] at truth
      contradiction
  case numEqual.cons.cons y ys =>
    cases cmp : decodeBinaryScriptNums flags x y with
    | error => simp [evaluate, cmp] at ok
    | ok p =>
      obtain ⟨i,j⟩ := p
      by_cases eq : i = j <;> simp_all [evaluate]
      rw [← ok.1.1, show (i == j) = false from beq_eq_false_iff_ne.mpr eq] at truth
      contradiction

theorem evaluate_verify_replacement {a b : ScriptElement} (replacement : verifyReplacement? a = some b)
    {o : CryptoOracle} {xs alt flags ctx top rest bs}
    (ok : evaluate o [a] xs alt flags ctx = .success (top :: rest) bs) (truth : castToBool top = true) :
    evaluate o [b] xs alt flags ctx = .success rest bs :=
  (fusedPair replacement).evaluates _ _ _ _ _ ok truth

private theorem checkedStack {st out} (ok : checkRuntimeStack st = .ok out) :
    out = st ∧ st.stack.length + st.altStack.length ≤ maxStackSize := by
  unfold checkRuntimeStack at ok
  split at ok <;> simp_all

private theorem FusedPair.runtime {a b} (pair : FusedPair a b) (o : ScriptCodeOracles)
    (flags : ScriptFlags) (ctx : TxContext) (base : ctx.sigVersion = .base)
    (st out : RuntimeState) {top rest} (ok : runtimeStep o a st flags ctx = .ok out)
    (active : out.conditions.all id = true) (stack : out.stack = top :: rest) (truth : castToBool top = true) :
    runtimeStep o b st flags ctx = .ok {out with stack := rest} := by
  have charge : chargeOperations b st flags ctx = chargeOperations a st flags ctx := by cases pair <;> rfl
  have oracle : o.forStep b st flags ctx = o.forStep a st flags ctx := by cases pair <;> rfl
  simp only [runtimeStep, charge, oracle, bind, Except.bind] at ok ⊢
  cases ch : chargeOperations a st flags ctx <;> simp only [ch] at ok ⊢
  case error => contradiction
  rename_i charged
  cases check : o.forStep a st flags ctx <;> simp only [check] at ok ⊢
  case error => contradiction
  rename_i oracle'
  have exec (e) (isPair : e = a ∨ e = b) :
      executeRuntimeElement oracle' e charged flags ctx =
        (if charged.conditions.all id then
          match evaluate oracle' [e] charged.stack charged.altStack flags ctx with
          | .failure err => .error err
          | .success stack alt => .ok {charged with stack, altStack := alt}
        else .ok charged) := by
    rcases isPair with rfl | rfl <;> cases pair <;>
      simp [executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags,
        prepareValidationWeight, base, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;>
      split <;> rfl
  simp only [runtimeInstruction, exec a (.inl rfl), exec b (.inr rfl), bind, Except.bind] at ok ⊢
  cases enabled : charged.conditions.all id <;> simp only [enabled, Bool.false_eq_true, ↓reduceIte] at ok ⊢
  · obtain ⟨rfl, _⟩ := checkedStack ok
    simp_all
  · cases ev : evaluate oracle' [a] charged.stack charged.altStack flags ctx with
    | failure => simp [ev] at ok
    | success next alt =>
      rw [ev] at ok
      obtain ⟨rfl, room⟩ := checkedStack ok
      dsimp at stack room
      subst next
      rw [pair.evaluates _ _ _ _ _ ev truth]
      simp [checkRuntimeStack, show ¬maxStackSize < rest.length + alt.length by simp at room; omega]

private theorem verifyLayout (code : Script) :
    compileVerify code = code ++ [.op .OP_VERIFY] ∨
    ∃ pre a b, code = pre ++ [a] ∧ FusedPair a b ∧ compileVerify code = pre ++ [b] := by
  cases rev : code.reverse with
  | nil =>
    have eq : code = [] := by simpa using congrArg List.reverse rev
    simp [eq]
  | cons last pre =>
    have eq : code = pre.reverse ++ [last] := by simpa using congrArg List.reverse rev
    rw [eq, compileVerify_append_singleton]
    cases fused : verifyReplacement? last with
    | none => exact .inl (by simp)
    | some op => exact .inr ⟨_, _, _, rfl, fusedPair fused, rfl⟩

private theorem verifyTop {t root} (s : Spend t root) {top} (truth : castToBool top = true) :
    BaseFrame s [.op .OP_VERIFY] [top] [] 1 1 := by
  intro st active room fits
  simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
    show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, truth,
    Nat.not_lt.mpr fits, show ¬1000 < st.stack.length + st.altStack.length by omega,
    bind, Except.bind, Except.map, pure, Except.pure]

/-- A successful child can be checked with v: under the same BASE scriptCode.
Fusion preserves the charge, including the active multisig key count.
The explicit VERIFY costs one more operation. -/
theorem BaseFrame.verify {t root} {s : Spend t root} {code input top extra peak}
    (child : BaseFrame s code input [top] (nonPushOpCount code + extra) peak) (truth : castToBool top = true) :
    BaseFrame s (compileVerify code) input [] (nonPushOpCount (compileVerify code) + extra) (max peak 1) := by
  rcases verifyLayout code with append | ⟨pre, a, b, rfl, pair, fused⟩
  · rw [append, nonPushOpCount_append]
    change BaseFrame _ _ _ _ (nonPushOpCount code + 1 + extra) _
    rw [Nat.add_right_comm]
    exact child.append (verifyTop s truth)
  · rw [fused]
    have cost : nonPushOpCount (pre ++ [b]) = nonPushOpCount (pre ++ [a]) := by
      rw [nonPushOpCount_append, nonPushOpCount_append]
      cases pair <;> rfl
    rw [cost]
    intro st active room fits
    have ok := child st active (by omega) fits
    rw [runSegment_append] at ok ⊢
    cases h : runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context pre
        {st with stack := input ++ st.stack} with
    | error => simp [h, Except.bind] at ok
    | ok mid =>
      simp only [h, Except.bind, runSegment] at ok ⊢
      cases step : runtimeStep ⟨s.oracles .base, s.compiled.bytes⟩ a mid s.flags.script s.context with
      | error => simp [step] at ok
      | ok out =>
        rw [step] at ok
        cases ok
        rw [pair.runtime _ _ _ rfl mid _ step active rfl truth]
        rfl

theorem NumericRows.verify {framed : Bool} {t root} {s : Spend t root} {f mods} (rows : NumericRows s f mods framed) :
    DynamicRows s (.v f) false framed := by
  intro sat w gen
  have raw := gen.generated
  cases sat
  · contradiction
  obtain ⟨_, _, extra, facts, charge, len, frame⟩ := rows true w (gen.reuse raw)
  have v := frame.verify facts.truth
  have bound : staticOpCount f ≤ staticOpCount (.v f) := by
    change nonPushOpCount (compileConcrete f) ≤ nonPushOpCount (compileVerify (compileConcrete f))
    rcases verifyLayout (compileConcrete f) with app | ⟨pre,a,b,eq,pair,fused⟩
    · rw [app, nonPushOpCount_append]; omega
    · rw [fused, eq, nonPushOpCount_append, nonPushOpCount_append]
      cases pair <;> exact Nat.le_refl _
  refine ⟨extra, charge, by omega, v.weakenPeak ?_⟩
  omega

end LeanMiniscript.Miniscript.Legacy
