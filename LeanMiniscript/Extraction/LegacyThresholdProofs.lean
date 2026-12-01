import LeanMiniscript.Extraction.LegacyConjunctionProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- A threshold of CHECKSIG children. Each W child swaps its signature
above the running total before checking it. -/
def keyThreshold (k : Nat) (first : PubKey) (rest : List PubKey) : CoreFragment :=
  .thresh k (.c (.pk_k first) :: rest.map fun j => .s (.c (.pk_k j)))

private inductive KeyRows (env : SatEnv) : List PubKey → Nat → Stack → Prop where
  | nil : KeyRows env [] 0 []
  | cons {keys n args sig} (key : PubKey) (value : Bool)
      (selected : if value then env.signatureFor key = some sig else sig = falseElement)
      (tail : KeyRows env keys n args) :
      KeyRows env (key :: keys) (value.toNat + n) (sig :: args)

private theorem KeyRows.length {env keys n args} (h : KeyRows env keys n args) :
    args.length = keys.length := by induction h <;> simp_all

private theorem KeyRows.snoc {env keys n args} (rows : KeyRows env keys n args)
    (k : PubKey) (v : Bool) (sig : ByteArray)
    (sel : if v then env.signatureFor k = some sig else sig = falseElement) :
    KeyRows env (keys ++ [k]) (n + v.toNat) (args ++ [sig]) := by
  induction rows with
  | nil => simpa using KeyRows.cons k v sel (.nil : KeyRows env [] 0 [])
  | cons key value selected _ ih =>
    simpa [Nat.add_assoc] using KeyRows.cons key value selected ih

private theorem rows_of_trace {env pairs n frames args}
    (tr : CandidatePair.ChoiceTrace pairs n frames args) (keys : List PubKey)
    (eq : keys.map (fun k => keyCandidates k [] env) = pairs) : KeyRows env keys n args.reverse := by
  induction tr generalizing keys with
  | nil =>
    obtain rfl : keys = [] := by simpa using eq
    exact .nil
  | sat tr sel ih | dsat tr sel ih =>
    obtain ⟨ks, tail, rfl, before, last⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨k, rfl, rfl⟩ := List.map_eq_singleton_iff.mp last
    have rows := ih ks before
    first
    | cases h : env.signatureFor k with
      | none => simp [keyCandidates, h, CandidateResult.usableWitness?] at sel
      | some sig =>
        simp [keyCandidates, h, CandidateResult.usableWitness?, CandidateResult.usable] at sel
        subst_vars
        simpa [Witness.combine] using rows.snoc k true sig h
    | simp [keyCandidates, CandidateResult.usableWitness?, CandidateResult.usable] at sel
      subst_vars
      simpa [Witness.combine] using rows.snoc k false falseElement rfl

private theorem thresholdRows {first ks k env args} (sat : Bool)
    (valid : candidateThresholdValid k (ks.length + 1))
    (generated : (if sat then satisfy (keyThreshold k first ks) env
      else dissatisfy (keyThreshold k first ks) env) = some args) :
    KeyRows env (first :: ks) (if sat then k else 0) args.reverse := by
  let children := CoreFragment.c (.pk_k first) :: ks.map (fun j => CoreFragment.s (.c (.pk_k j)))
  have guard : candidateThresholdValid k children.length := by simpa [children] using valid
  have eq : (first :: ks).map (fun j => keyCandidates j [] env) =
      children.map (satisfactionCandidates · env) := by
    simp [children, List.map_map, Function.comp_def, satisfactionCandidates]
  cases sat with
  | true =>
    change (satisfactionCandidates (.thresh k children) env).sat.usableWitness? = some args at generated
    rw [satisfactionCandidates_thresh_sat k children env guard] at generated
    obtain ⟨_, tr⟩ := CandidatePair.thresholdSatisfaction_choiceTrace generated
    exact rows_of_trace tr _ eq
  | false =>
    change (satisfactionCandidates (.thresh k children) env).dsat.usableWitness? = some args at generated
    rw [satisfactionCandidates_thresh_dsat k children env guard] at generated
    obtain ⟨_, tr⟩ := CandidatePair.thresholdDissatisfaction_choiceTrace generated
    exact rows_of_trace tr _ eq

private abbrev state (stack : Stack) (op : Nat) : RuntimeState :=
  {stack, altStack := [], weight := 0, operationCount := op}

private abbrev segment {t f} (s : Spend t f) :=
  runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context

private def tailScript (ks : List PubKey) :=
  compileThreshTailWithKeyHash concreteKeyHash (ks.map (fun j => CoreFragment.s (.c (.pk_k j))))

private theorem tailScript_cons (j : PubKey) (ks : List PubKey) :
    tailScript (j :: ks) = [.op .OP_SWAP] ++ compileConcrete (.c (.pk_k j)) ++
      [.op .OP_ADD] ++ tailScript ks := by rfl

private theorem swap {t f} (s : Spend t f) (x y : ByteArray) (xs : Stack) (op : Nat)
    (room : xs.length + 2 ≤ 1000) (budget : op + 1 ≤ 201) :
    segment s [.op .OP_SWAP] (state (x :: y :: xs) op) = .ok (state (y :: x :: xs) (op+1)) := by
  simp [segment, state, runSegment, runtimeStep, chargeOperations, chargedOperationCount,
    opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
    executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
    evaluate, checkRuntimeStack, Spend.context, maxOpsPerScript, maxStackSize, maxScriptElementSize,
    Nat.not_lt.mpr room, Nat.not_lt.mpr budget, bind, Except.bind, Except.map, pure, Except.pure]

private theorem add {t f} (s : Spend t f) (v : Bool) (acc : Nat) (xs : Stack) (op : Nat)
    (num : acc < 2147483648) (room : xs.length + 1 ≤ 1000) (budget : op + 1 ≤ 201) :
    segment s [.op .OP_ADD] (state (boolToElement v :: scriptNat acc :: xs) op) =
      .ok (state (scriptNat (acc + v.toNat) :: xs) (op+1)) := by
  have bit : boolToElement v = scriptNat v.toNat := by cases v <;> rfl
  have small : v.toNat < maxArithmeticScriptNatExclusive := by cases v <;> decide
  have decoded : decodeBinaryScriptNums s.flags.script (boolToElement v) (scriptNat acc) =
      .ok (Int.ofNat v.toNat, Int.ofNat acc) := by
    simp [bit, decodeBinaryScriptNums, decodeScriptNum_scriptNat_of_lt num, decodeScriptNum_scriptNat_of_lt small,
      bind, Except.bind, pure, Except.pure]
  simp [segment, state, runSegment, runtimeStep, chargeOperations, chargedOperationCount,
    opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
    executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
    evaluate, checkRuntimeStack, Spend.context, maxOpsPerScript, maxStackSize, maxScriptElementSize,
    Nat.not_lt.mpr room, Nat.not_lt.mpr budget, decoded, bind, Except.bind, Except.map, pure, Except.pure]
  simp [scriptNat, Int.add_comm]

private theorem tailRun {t root} (s : Spend t root) (run : Run s) {ks n args}
    (rows : KeyRows s.env ks n args)
    (valid : ∀ j ∈ ks, KeyEncoding.validatePublicKey j.bytes = true)
    (members : ∀ j ∈ ks, j ∈ root.keys) (acc op : Nat)
    (bounded : acc + ks.length ≤ 201) (budget : op + 3 * ks.length ≤ 201) :
    segment s (tailScript ks) (state (scriptNat acc :: args) op) =
      .ok (state [scriptNat (acc + n)] (op + 3 * ks.length)) := by
  induction rows generalizing acc op with
  | nil => simp [tailScript, compileThreshTailWithKeyHash, segment, runSegment]
  | @cons keys n args sig key v sel tail ih =>
    simp only [List.length_cons] at budget bounded ⊢
    have len := tail.length
    have bit : v.toNat ≤ 1 := by cases v <;> decide
    have start := swap s (scriptNat acc) sig args op (by omega) (by omega)
    have ck := generated_pk_segment s run key (members _ (.head _)) (valid _ (.head _))
      v sig sel (scriptNat acc :: args) (op+1) (by simp; omega) (by omega)
    have sum := add s v acc args (op+2) (by omega) (by omega) (by omega)
    have rest := ih (fun j m => valid j (.tail _ m)) (fun j m => members j (.tail _ m))
      (acc+v.toNat) (op+3) (by omega) (by omega)
    rw [tailScript_cons]
    simp only [segment, runSegment_append] at start sum rest ⊢
    rw [start]
    change ((runSegment _ _ _ _ _).bind _).bind _ = _
    rw [ck]
    change (runSegment _ _ _ _ _).bind _ = _
    rw [sum]
    simp only [Except.bind]
    simpa [Nat.add_assoc, Nat.mul_add, Nat.add_left_comm, Nat.add_comm] using rest

private theorem compareCount {t f} (s : Spend t f) (k n op : Nat)
    (small : (scriptNat k).size ≤ 520) (budget : op + 1 ≤ 201) :
    segment s [.pushNum k, .op .OP_EQUAL] (state [scriptNat n] op) =
      .ok (state [boolToElement (decide (scriptNat k = scriptNat n))] (op+1)) := by
  change (scriptNum k).size ≤ 520 at small
  have ev (o : CryptoOracle) (ctx : TxContext) :
      evaluate o [.op .OP_EQUAL] [scriptNum (k : Int), scriptNat n] [] s.flags.script ctx =
        .success [boolToElement (decide (scriptNat k = scriptNat n))] [] := by
    change evaluate _ _ [scriptNat k, scriptNat n] _ _ _ = _
    by_cases eq : scriptNat k = scriptNat n <;> simp [evaluate, eq, boolToElement]
  simp [segment, state, runSegment, runtimeStep, chargeOperations, chargedOperationCount,
      opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
      executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
      ev, evaluate, checkRuntimeStack, Spend.context, maxOpsPerScript, maxStackSize, maxScriptElementSize,
      Nat.not_lt.mpr small, Nat.not_lt.mpr budget, bind, Except.bind, Except.map, pure, Except.pure]

private theorem thresholdKeys (k first ks) : (keyThreshold k first ks).keys = first :: ks := by
  suffices CoreFragment.keysList (ks.map fun j => .s (.c (.pk_k j))) = ks by
    simp [keyThreshold, CoreFragment.keys, CoreFragment.keysList, this]
  induction ks with
  | nil => rfl
  | cons j js ih => simp [CoreFragment.keysList, CoreFragment.keys, ih]

private theorem thresholdParams {t k first ks} (c : Compiled t (keyThreshold k first ks)) :
    candidateThresholdValid k (ks.length + 1) ∧
    (∀ j ∈ first :: ks, KeyEncoding.validatePublicKey j.bytes = true) ∧
    1 + 3 * ks.length + 1 ≤ 201 := by
  have allowed := c.allowed
  simp only [keyThreshold, fragmentAllowed, listAllowed, Bool.and_eq_true, decide_eq_true_eq,
    List.length_cons, List.length_map] at allowed
  obtain ⟨⟨⟨pos, upper⟩, num⟩, head, tail⟩ := allowed
  refine ⟨⟨by omega, upper, ArithmeticScriptNatSafe.of_lt num⟩, ?_, ?_⟩
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact head
    · suffices ∀ js : List PubKey, listAllowed (js.map (fun x => .s (.c (.pk_k x)))) = true →
          j ∈ js → KeyEncoding.validatePublicKey j.bytes = true from this ks tail mem
      intro js
      induction js with
      | nil => simp
      | cons x xs ih =>
        intro ok inside
        obtain ⟨valid, rest⟩ := Bool.and_eq_true_iff.mp ok
        exact (List.mem_cons.mp inside).elim (fun h => h ▸ valid) (ih rest)
  · obtain ⟨_, _, limit⟩ := consensus_satisfaction_op_bound c
    rw [← nonPushOpCount_compileForResourceAnalysis, ← nonPushOpCount_compileConcrete] at limit
    have tailOps (js : List PubKey) : nonPushOpCount (tailScript js) = 3 * js.length := by
      induction js with
      | nil => rfl
      | cons j js ih =>
        change nonPushOpCount (.op .OP_SWAP :: .pushData j.bytes :: .op .OP_CHECKSIG ::
          .op .OP_ADD :: tailScript js) = _
        simp [nonPushOpCount_cons, isNonPushElement, ih, Nat.mul_add, Nat.add_comm]
        omega
    change nonPushOpCount (([.pushData first.bytes, .op .OP_CHECKSIG] ++ tailScript ks) ++
      [.pushNum k, .op .OP_EQUAL]) + _ ≤ 201 at limit
    simp only [nonPushOpCount_eq_map_sum, List.map_append, List.sum_append] at limit
    rw [← nonPushOpCount_eq_map_sum (tailScript ks), tailOps] at limit
    simp [isNonPushElement] at limit
    omega

/-- Both generated projections of an arbitrary admitted k-of-n CHECKSIG
threshold execute on the complete BASE scriptCode, including its scriptSig
and (for P2SH) the redeem-script push and outer digest check. -/
theorem keyThreshold_verdict {t k first ks} (s : Spend t (keyThreshold k first ks))
    (run : Run s) (key : CoreKeyPathChecker) (sat : Bool) {args : Witness}
    (fr : s.Framed args) (gen : (if sat then satisfy (keyThreshold k first ks) s.env
      else dissatisfy (keyThreshold k first ks) s.env) = some args) :
    s.verdict key args = if sat then .ok () else .error (.script .evalFalse) := by
  obtain ⟨valid, keys, cost⟩ := thresholdParams s.compiled
  have rows := thresholdRows sat valid gen
  have total : ∃ n, KeyRows s.env (first :: ks) n args.reverse ∧ n = (if sat then k else 0) :=
    ⟨_, rows, rfl⟩
  obtain ⟨n, row, selectedCount⟩ := total
  generalize hs : args.reverse = stack at row
  cases row with
  | @cons _ n tail sig _ v sel rest =>
    have firstRun := generated_pk_segment s run first (by simp [thresholdKeys]) (keys _ (.head _))
      v sig sel tail 0 (by have := rest.length; omega) (by decide)
    have bit : v.toNat ≤ 1 := by cases v <;> decide
    have tailExec := tailRun s run rest (fun j m => keys j (.tail _ m))
      (fun j m => by simp [thresholdKeys, m]) v.toNat 1 (by omega) (by omega)
    have small := compiled_push_bound s.compiled.allowed (.pushNum k) (by
      simp [keyThreshold, compileConcrete, compileWithKeyHash])
    have compare := compareCount s k (v.toNat + n) (1 + 3 * ks.length)
      (Nat.le_trans small (by decide)) cost
    have test : decide (scriptNat k = scriptNat (v.toNat + n)) = sat := by
      rw [selectedCount]
      cases sat <;> simp [candidateThresholdValid_scriptNat_ne_zero valid]
    rw [test] at compare
    have bitRep : boolToElement v = scriptNat v.toNat := by cases v <;> rfl
    rw [bitRep] at firstRun
    rw [compiled_segment_verdict s key args fr run.p2sh, ← TransactionOracleTrace.family_eq_spec, hs]
    change ((segment s ((compileConcrete (.c (.pk_k first)) ++ tailScript ks) ++
      [.pushNum k, .op .OP_EQUAL]) _).bind finishSegment).bind _ = _
    simp only [segment, runSegment_append] at tailExec compare ⊢
    rw [firstRun]
    simp only [Except.bind, tailExec, compare]
    cases sat <;> simp [finishSegment, stackVerdict, requireTruthy, bind, Except.bind]
    rfl

/-- The threshold verdict discharges the satisfaction, dissatisfaction and
resource obligations on bare and P2SH key thresholds. -/
theorem keyThreshold_claims {t k first ks} (s : Spend t (keyThreshold k first ks))
    (run : Run s) (key : CoreKeyPathChecker) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  refine ⟨fun _ fr gen => keyThreshold_verdict s run key true fr (satisfyFinal_some_satisfy gen),
    fun _ fr gen => keyThreshold_verdict s run key false fr gen, ?_⟩
  intro args fr gen e failed
  rcases gen with sat | dsat
  · rw [keyThreshold_verdict s run key true fr sat] at failed
    contradiction
  · rw [keyThreshold_verdict s run key false fr dsat] at failed
    cases failed
    rfl

end LeanMiniscript.Miniscript.Legacy
