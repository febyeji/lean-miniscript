import LeanMiniscript.Extraction.LegacyCanonicalRecoveryProofs
import LeanMiniscript.Script.Equivalence

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

private theorem fixedOracle {o : ScriptCodeOracles} {e st flags ctx oracle}
    (fixed : flags.constScriptCode = true)
    (ok : o.forStep e st flags ctx = .ok oracle) : oracle = o.oracleFor o.scriptCode := by
  simp only [ScriptCodeOracles.forStep, fixed, Bool.and_true, decide_eq_true_eq] at ok
  generalize hd : removeSignatures o.scriptCode _ = deleted at ok
  obtain ⟨code, n⟩ := deleted
  by_cases zero : n = 0
  · have eq := LegacyDeletion.removeSignatures_unchanged ((congrArg Prod.snd hd).trans zero)
    simp only [hd] at eq
    simpa [zero, eq, pure, Except.pure] using ok.symm
  · simp [Nat.pos_of_ne_zero zero, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

private theorem fixedStep {o : ScriptCodeOracles} {e st flags ctx out}
    (fixed : flags.constScriptCode = true) (ok : runtimeStep o e st flags ctx = .ok out) :
    runtimeStep (o.oracleFor o.scriptCode) e st flags ctx = .ok out := by
  rw [runtimeStep_withoutScriptCode]
  simp only [runtimeStep, bind, Except.bind] at ok
  cases ch : chargeOperations e st flags ctx <;> simp only [ch, Except.bind] at ok ⊢
  case error => contradiction
  cases choice : o.forStep e st flags ctx <;> simp only [choice] at ok
  case error => contradiction
  simpa [fixedOracle fixed choice] using ok

private theorem fixedRuntime {o : ScriptCodeOracles} {flags : ScriptFlags} {ctx : TxContext}
    (fixed : flags.constScriptCode = true) {code st out} (ok : runSegment o flags ctx code st = .ok out)
    (closed : out.conditions = []) :
    evaluateRuntime (o.oracleFor o.scriptCode) code st flags ctx = .success out.stack out.altStack out.weight := by
  induction code generalizing st with
  | nil => cases ok; simp [evaluateRuntime, finishRuntime, closed]
  | cons e es ih =>
    cases step : runtimeStep o e st flags ctx with
    | error => simp [runSegment, step] at ok
    | ok mid =>
      rw [evaluateRuntime, fixedStep fixed step]
      exact ih (by simpa [runSegment, step] using ok)

private theorem eraseWeight {o : CryptoOracle} {flags : ScriptFlags} {ctx : TxContext}
    (base : ctx.sigVersion = .base) {code xs alt w ys bs v}
    (ok : evaluateWithValidationWeight o code xs alt flags ctx w = .success ys bs v) :
    evaluate o code xs alt flags ctx = .success ys bs := by
  cases eqCode : code with
  | nil => simp_all [evaluateWithValidationWeight, evaluate]
  | cons e es =>
    rw [eqCode] at ok
    rw [evaluateWithValidationWeight.eq_def] at ok
    cases br : e.isBranch with
    | false =>
      rw [evaluate_cons_of_not_branch e es xs alt flags ctx br o]
      cases one : evaluate o [e] xs alt flags ctx with
      | failure => simp [br, prepareValidationWeight, base, one] at ok
      | success => exact eraseWeight base (by simpa [br, prepareValidationWeight, base, one] using ok)
    | true =>
      rw [evaluate_cons_of_branch e es xs alt flags ctx br o]
      cases xs with
      | nil => simp [br] at ok
      | cons top xs =>
        simp only [br, ↓reduceIte] at ok
        simp only [base, minimalIfSatisfied, ↓reduceIte] at ok ⊢
        split at ok
        · unfold finishWeightedUnclosed at ok
          split at ok <;> contradiction
        · rename_i frame splitEq
          rw [splitEq]
          exact eraseWeight base ok
termination_by code.length
decreasing_by
  all_goals rw [eqCode]; simp only [List.length_cons]
  · omega
  · exact Nat.lt_succ_of_le (Nat.le_of_lt (ConditionalFrame.select_length_lt (by assumption) _))

/-- A successful standard P2SH competitor gives a clean execution of the concrete
compiler output with the transaction checker fixed to the original redeem bytes. -/
theorem p2sh_competing_evaluate {f} (s : Spend .p2sh f) (key : CoreKeyPathChecker) {other}
    (fr : s.Framed other) (p2sh : s.flags.p2sh = true) (policy : StandardCanonical s other)
    (cltv : s.flags.script.checkLockTimeVerify = true) (csv : s.flags.script.checkSequenceVerify = true)
    (ok : s.verdict key other = .ok ()) :
    ∃ top alt, evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) other.reverse []
      s.flags.script s.context = .success [top] alt ∧ castToBool top = true := by
  obtain ⟨out, top, run, closed, stack, truth⟩ := (p2sh_clean_verdict_iff s key fr p2sh policy.cleanStack).mp ok
  have ev := fixedRuntime policy.constScriptCode run closed
  refine ⟨top, out.altStack, ?_, truth⟩
  rw [← stack]
  exact eraseWeight (ctx := s.context) rfl (evaluateWithRuntimeLimits_erase_success cltv csv ev)

/-- A balanced conditional consumes its selector and evaluates the chosen child
followed by the suffix. The one-arm form skips directly to the suffix on false. -/
theorem evaluate_conditional (o : CryptoOracle) (flags : ScriptFlags) (ctx : TxContext)
    {e : ScriptElement} (br : e.isBranch = true) (body : Script) (other : Option Script)
    (balanced : BalancedControlFlow body) (altBalanced : ∀ code ∈ other, BalancedControlFlow code)
    (suffix : Script) (xs alt : Stack) :
    let tail := match other with
      | none => body ++ [.op .OP_ENDIF] ++ suffix
      | some code => body ++ [.op .OP_ELSE] ++ code ++ [.op .OP_ENDIF] ++ suffix
    evaluate o (e :: tail) xs alt flags ctx =
      match xs with
      | [] => .failure .stackUnderflow
      | x :: rest => if minimalIfSatisfied flags ctx.sigVersion x then
          evaluate o ((if e.branchChoice x then body else other.getD []) ++ suffix) rest alt flags ctx
        else .failure (minimalIfError ctx.sigVersion) := by
  dsimp only
  rw [evaluate_cons_of_branch e _ _ _ _ _ br o]
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases other with
    | none =>
      rw [splitConditional_balanced_ifThen balanced]
      cases h : e.branchChoice x <;> simp [h, ConditionalFrame.select, selectConditionalBranches]
    | some code =>
      rw [splitConditional_balanced_ifElse balanced (altBalanced code rfl)]
      cases h : e.branchChoice x <;> simp [h, ConditionalFrame.select, selectConditionalBranches]

/-- At any balanced child boundary, a concrete evaluator run factors through
the child's two output stacks, including inside a selected conditional. -/
theorem evaluate_balanced_append (o : CryptoOracle) (flags : ScriptFlags) (ctx : TxContext)
    {code : Script} (balanced : BalancedControlFlow code) (suffix : Script) (xs alt : Stack) :
    evaluate o (code ++ suffix) xs alt flags ctx =
      match evaluate o code xs alt flags ctx with
      | .failure err => .failure err
      | .success ys bs => evaluate o suffix ys bs flags ctx := by
  induction balanced generalizing suffix xs alt
  case nil => simp [evaluate]
  case atom e normal =>
    have ordinary : e.isBranch = false := by
      cases e <;> try rfl
      rename_i op
      cases op <;> first | rfl | contradiction
    exact evaluate_cons_of_not_branch e _ _ _ _ _ ordinary o
  case append left right =>
    rw [List.append_assoc, left, left]
    split <;> first | rfl | apply right
  case' ifThen b hb ih => have route := evaluate_conditional o flags ctx (e := .op .OP_IF) rfl b none hb (by simp)
  case' notifThen b hb ih => have route := evaluate_conditional o flags ctx (e := .op .OP_NOTIF) rfl b none hb (by simp)
  case' ifElse b c hb hc ih jc =>
    have route := evaluate_conditional o flags ctx (e := .op .OP_IF) rfl b (some c) hb (by simpa using hc)
  case' notifElse b c hb hc ih jc =>
    have route := evaluate_conditional o flags ctx (e := .op .OP_NOTIF) rfl b (some c) hb (by simpa using hc)
  all_goals
    have full := route suffix xs alt
    have alone := route [] xs alt
    dsimp only at full alone
    simp only [List.append_nil] at alone
    simp only [List.append_assoc, List.cons_append, List.nil_append] at full alone ⊢
    rw [full, alone]
    cases xs <;> simp only
    split <;> simp_all only
    split <;> first | exact ih .. | exact jc .. | simp [evaluate]

/-- Successful execution of an admitted child and its suffix exposes both
intermediate stacks. No choice of consumed argument count is needed. -/
theorem evaluate_append_success {o flags ctx code suffix xs alt ys bs}
    (balanced : BalancedControlFlow code)
    (ok : evaluate o (code ++ suffix) xs alt flags ctx = .success ys bs) :
    ∃ mid aux, evaluate o code xs alt flags ctx = .success mid aux ∧
      evaluate o suffix mid aux flags ctx = .success ys bs := by
  rw [evaluate_balanced_append _ _ _ balanced] at ok
  split at ok <;> first | contradiction | exact ⟨_, _, by assumption, ok⟩

end LeanMiniscript.Miniscript.Legacy
