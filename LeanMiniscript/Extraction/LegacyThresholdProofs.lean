import LeanMiniscript.Extraction.LegacyConjunctionProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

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

private theorem compareCount {t f} (s : Spend t f) (k n op : Nat) (extra : Stack)
    (room : extra.length + 2 ≤ 1000) (small : (scriptNat k).size ≤ 520) (budget : op + 1 ≤ 201) :
    segment s [.pushNum k, .op .OP_EQUAL] (state (scriptNat n :: extra) op) =
      .ok (state (boolToElement (decide (scriptNat k = scriptNat n)) :: extra) (op+1)) := by
  change (scriptNum k).size ≤ 520 at small
  have ev (o : CryptoOracle) (ctx : TxContext) :
      evaluate o [.op .OP_EQUAL] (scriptNum (k : Int) :: scriptNat n :: extra) [] s.flags.script ctx =
        .success (boolToElement (decide (scriptNat k = scriptNat n)) :: extra) [] := by
    change evaluate _ _ (scriptNat k :: scriptNat n :: extra) _ _ _ = _
    by_cases eq : scriptNat k = scriptNat n <;> simp [evaluate, eq, boolToElement]
  simp [segment, state, runSegment, runtimeStep, chargeOperations, chargedOperationCount,
      opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
      executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
      ev, evaluate, checkRuntimeStack, Spend.context, maxOpsPerScript, maxStackSize, maxScriptElementSize,
      Nat.not_lt.mpr small, Nat.not_lt.mpr budget, Nat.not_lt.mpr room,
      show ¬1000 < extra.length + 1 by omega, bind, Except.bind, Except.map, pure, Except.pure]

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
    have compare := compareCount s k (v.toNat + n) (1 + 3 * ks.length) [] (by decide)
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

private abbrev check {t f} (s : Spend t f) (key : PubKey) (sig : ByteArray) :=
  pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig key.bytes

private inductive Observed {t f} (s : Spend t f) : List PubKey → Nat → Stack → Prop where
  | nil : Observed s [] 0 []
  | cons {k b keys n args} (v : Bool) (result : check s k b = .ok v)
      (tail : Observed s keys n args) : Observed s (k :: keys) (v.toNat + n) (b :: args)

private theorem Observed.count_le {t f} {s : Spend t f} {ks n xs} (rows : Observed s ks n xs) :
    n ≤ ks.length := by
  induction rows with
  | nil => rfl
  | cons v _ _ ih => cases v <;> simp_all <;> omega

private theorem swap_missing {t f} (s : Spend t f) (x : ByteArray) (op : Nat)
    (budget : op + 1 ≤ 201) :
    segment s [.op .OP_SWAP] (state [x] op) = .error (.script .stackUnderflow) := by
  simp [segment, runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, Spend.context,
    maxOpsPerScript, maxScriptElementSize, Nat.not_lt.mpr budget, bind, Except.bind, Except.map, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]

private theorem readTail {t f} (s : Spend t f) (ks : List PubKey)
    (valid : ∀ j ∈ ks, KeyEncoding.validatePublicKey j.bytes = true)
    (xs : Stack) (acc op : Nat) (room : xs.length + 2 ≤ 1000)
    (bound : acc + ks.length ≤ 201) (budget : op + 3 * ks.length ≤ 201)
    {out} (ok : segment s (tailScript ks) (state (scriptNat acc :: xs) op) = .ok out) :
    ∃ n used extra, xs = used ++ extra ∧ Observed s ks n used ∧
      out = state (scriptNat (acc + n) :: extra) (op + 3 * ks.length) := by
  induction ks generalizing xs acc op with
  | nil =>
    change Except.ok (state (scriptNat acc :: xs) op) = .ok out at ok
    exact ⟨0, [], xs, rfl, .nil, by simpa using (Except.ok.inj ok).symm⟩
  | cons k ks ih =>
    simp only [List.length_cons] at bound budget ⊢
    rw [tailScript_cons] at ok
    simp only [segment, runSegment_append] at ok
    cases xs with
    | nil =>
      have step := swap_missing s (scriptNat acc) op (by omega)
      simp only [segment] at step
      rw [step] at ok
      contradiction
    | cons b bs =>
      simp only [List.length_cons] at room
      have step := swap s (scriptNat acc) b bs op (by omega) (by omega)
      simp only [segment] at step
      rw [step] at ok
      change ((segment s (compileConcrete (.c (.pk_k k))) (state (b :: scriptNat acc :: bs) (op+1))).bind _).bind _ = _ at ok
      simp only [segment] at ok
      rw [pk_segment_result s k (valid k (.head _)) (b :: scriptNat acc :: bs) (op+1) (by simp; omega) (by omega)] at ok
      cases ck : check s k b with
      | error err =>
        unfold check at ck
        simp [ck, Except.bind] at ok
      | ok v =>
        have bit : v.toNat ≤ 1 := by cases v <;> decide
        unfold check at ck
        simp only [ck, Except.bind] at ok
        have addRun := add s v acc bs (op+2) (by omega) (by omega) (by omega)
        simp only [segment] at addRun
        rw [addRun] at ok
        obtain ⟨n, used, extra, rfl, observed, result⟩ := ih
          (fun j m => valid j (.tail _ m)) bs (acc+v.toNat) (op+3) (by omega) (by omega) (by omega) ok
        exact ⟨v.toNat+n, b::used, extra, rfl, .cons v ck observed,
          by simpa [Nat.add_assoc, Nat.mul_add, Nat.add_left_comm, Nat.add_comm] using result⟩

private theorem bind_ok {α β ε : Type} {x : Except ε α} {next : α → Except ε β} {v}
    (ok : x.bind next = .ok v) : ∃ a, x = .ok a ∧ next a = .ok v := by
  cases x with
  | error e => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

private theorem readThreshold {k first ks} (s : Spend .p2sh (keyThreshold k first ks))
    (run : Run s) (key : CoreKeyPathChecker) {other : Witness} (fr : s.Framed other)
    (clean : s.flags.cleanStack = true) (ok : s.verdict key other = .ok ()) :
    Observed s (first :: ks) k other.reverse := by
  obtain ⟨valid, keys, cost⟩ := thresholdParams s.compiled
  have room := fr.2 rfl
  rw [compiled_segment_verdict s key other fr run.p2sh, ← TransactionOracleTrace.family_eq_spec] at ok
  change ((segment s ((compileConcrete (.c (.pk_k first)) ++ tailScript ks) ++
    [.pushNum k, .op .OP_EQUAL]) _).bind finishSegment).bind _ = _ at ok
  simp only [segment, runSegment_append] at ok
  obtain ⟨_, finish, accepted⟩ := bind_ok ok
  obtain ⟨_, script, closed⟩ := bind_ok finish
  obtain ⟨_, children, cmp⟩ := bind_ok script
  obtain ⟨_, head, tail⟩ := bind_ok children
  generalize hx : other.reverse = xs at head ⊢
  have len : xs.length = other.length := by simp [← hx]
  rw [pk_segment_result s first (keys _ (.head _)) xs 0 (by omega) (by decide)] at head
  cases xs with
  | nil => contradiction
  | cons b bs =>
    cases ck : check s first b with
    | error err =>
      unfold check at ck
      simp [ck] at head
    | ok v =>
      unfold check at ck
      simp only [ck, Except.ok.injEq] at head
      subst_vars
      have rep : boolToElement v = scriptNat v.toNat := by cases v <;> rfl
      rw [rep] at tail
      have bit : v.toNat ≤ 1 := by cases v <;> decide
      simp only [List.length_cons] at len
      obtain ⟨n, used, extra, rfl, seen, rfl⟩ := readTail s ks (fun j m => keys j (.tail _ m))
        bs v.toNat 1 (by omega) (by omega) (by omega) tail
      have small := compiled_push_bound s.compiled.allowed (.pushNum k) (by
        simp [keyThreshold, compileConcrete, compileWithKeyHash])
      have result := compareCount s k (v.toNat+n) _ extra (by simp at len; omega) (Nat.le_trans small (by decide)) cost
      simp only [segment] at result
      rw [result] at cmp
      cases cmp
      cases closed
      by_cases eq : scriptNat k = scriptNat (v.toNat+n)
      · have same := congrArg (fun x => decodeScriptNum x false maxArithmeticScriptNumBytes) eq
        have nBound := seen.count_le
        rw [CandidateThresholdValid.decode valid, decodeScriptNum_scriptNat_of_lt (n := v.toNat+n) (by change _ < 2147483648; omega)] at same
        have count := Int.ofNat.inj (Except.ok.inj same)
        cases extra with
        | nil => simpa [count] using Observed.cons v ck seen
        | cons x xs => simp [eq, stackVerdict, requireTruthy, clean, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
      · simp [eq, stackVerdict, requireTruthy, bind, Except.bind] at accepted

private theorem checkedFalse {t f} (s : Spend t f) {b j} (nullFail : s.flags.script.nullFail = true)
    (failed : check s j b = .ok false) : b = falseElement := by
  by_contra nonempty
  have rejects : ¬nullFailSatisfied s.flags.script [b] := by
    simpa [nullFailSatisfied, nullFail, show falseElement = ByteArray.empty from rfl] using nonempty
  cases del : coreFindAndDelete s.compiled.bytes (coreSignaturePush b) with
  | mk code count =>
    simp only [check, pkCheck, del] at failed
    split at failed
    · contradiction
    cases enc : checkSigEncodingFor s.flags.script .base b j.bytes with
    | error => simp [checkSigWithEncoding, enc] at failed
    | ok u =>
      cases u
      cases raw : (s.oracles .base code).checkSig b j.bytes s.context.sigHash <;>
        simp [checkSigWithEncoding, checkedVerifySigFor, enc, raw, rejects] at failed

private theorem KeyRows.discloses {env ks n args} (h : KeyRows env ks n args)
    {b : ByteArray} (mem : b ∈ args) (nonempty : b ≠ falseElement) :
    ∃ j, (j,b) ∈ ks.zip args ∧ env.signatureFor j = some b := by
  induction h with
  | nil => contradiction
  | @cons keys n rest sig key v sel tail ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · cases v with
      | false => exact (nonempty sel).elim
      | true => exact ⟨key, .head _, sel⟩
    · obtain ⟨j, found, hit⟩ := ih inside
      exact ⟨j, .tail _ found, hit⟩

private theorem compareRows {t f} (s : Spend t f) (nullFail : s.flags.script.nullFail = true)
    {keys g a gen used} (published : KeyRows s.env keys g gen) (actual : Observed s keys a used)
    (distinct : keys.Nodup)
    (known : ∀ b ∈ used, ∀ j ∈ keys, check s j b = .ok true →
      (j,b) ∈ keys.zip gen ∧ b ≠ falseElement) :
    a ≤ g ∧ (a = g → used = gen) := by
  induction published generalizing a used with
  | nil =>
    cases actual
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | @cons keys g gen sig key v sel previous ih =>
    cases actual with
    | @cons _ b _ a used w ck tail =>
      obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
      have rest := ih tail nodup (by
        intro x mem j member pass
        obtain ⟨hit, nonempty⟩ := known x (.tail _ mem) j (.tail _ member) pass
        refine ⟨?_, nonempty⟩
        rcases List.mem_cons.mp hit with same | found
        · have sameKey := congrArg Prod.fst same
          exact (fresh ((show j = key from sameKey) ▸ member)).elim
        · exact found)
      cases w with
      | false =>
        have empty := checkedFalse s nullFail ck
        cases v with
        | false => exact ⟨by simpa using rest.1, fun eq => by simp_all⟩
        | true => refine ⟨by simp; omega, fun eq => ?_⟩; simp at eq; omega
      | true =>
        obtain ⟨found, nonempty⟩ := known b (.head _) key (.head _) ck
        have same : b = sig := by
          rcases List.mem_cons.mp found with same | missed
          · exact congrArg Prod.snd same
          · exact (fresh (List.of_mem_zip missed).1).elim
        cases v with
        | false => exact (nonempty (same.trans sel)).elim
        | true => exact ⟨by simp; omega, fun eq => by simp_all⟩

/-- Under the fixed redeem script and canonical push serializer, a standard
competitor has one slot per key and exactly k successful checks. Disclosure
and unique-key validity force each successful slot to be the published one. -/
theorem keyThreshold_unique {k first ks} (s : Spend .p2sh (keyThreshold k first ks))
    (run : Run s) (key : CoreKeyPathChecker) : Claim s key .standardCanonicalNonMalleability := by
  intro args other _ framed _ standard generated reuse ok
  obtain ⟨valid, _, _⟩ := thresholdParams s.compiled
  have gen : KeyRows s.env (first :: ks) k args.reverse :=
    thresholdRows true valid (satisfyFinal_some_satisfy generated)
  have actual := readThreshold s run key framed standard.cleanStack ok
  have nodup := run.typedKeys
  rw [CoreFragment.NoDuplicateKeys, thresholdKeys] at nodup
  have recovered := compareRows s standard.nullFail gen actual nodup (by
    intro b mem j hj ck
    have member : j ∈ (keyThreshold k first ks).keys := by simpa [thresholdKeys] using hj
    obtain ⟨guard, _, accepts⟩ := (pk_transaction_iff ..).mp ck
    rw [LegacyDeletion.unchanged_of_zero _ _ (guard standard.constScriptCode)] at accepts
    have nonempty : b ≠ falseElement := fun eq => accepts.1 (eq ▸ rfl)
    have published := reuse.signature b (List.mem_reverse.mp mem) j member accepts
    obtain ⟨p, found, selected⟩ := gen.discloses (List.mem_reverse.mpr published) nonempty
    have pm : p ∈ (keyThreshold k first ks).keys := by
      rw [thresholdKeys]
      exact (List.of_mem_zip found).1
    have same := reuse.uniqueKey b (List.mem_reverse.mp mem) j member p pm accepts (run.signature p pm b selected).1
    exact ⟨same ▸ found, nonempty⟩)
  exact congrArg s.scriptSig (by simpa using congrArg List.reverse (recovered.2 rfl))

theorem thresholdSatisfaction (t : Target) : Obligation .threshold t .satisfaction := by
  rintro _ ⟨_, _, _, rfl⟩ s run key
  exact (keyThreshold_claims s run key).1

theorem thresholdDissatisfaction (t : Target) : Obligation .threshold t .dissatisfaction := by
  rintro _ ⟨_, _, _, rfl⟩ s run key
  exact (keyThreshold_claims s run key).2.1

theorem thresholdResourceLimits (t : Target) : Obligation .threshold t .resourceLimits := by
  rintro _ ⟨_, _, _, rfl⟩ s run key
  exact (keyThreshold_claims s run key).2.2

theorem thresholdStandardCanonicalNonMalleability (t : Target) :
    Obligation .threshold t .standardCanonicalNonMalleability := by
  rintro _ ⟨k, first, ks, rfl⟩ s run key
  cases t with
  | p2sh => exact keyThreshold_unique s run key
  | bare =>
    intro args other _ _ policy
    exact Bool.noConfusion (policy.bareTemplate rfl)

end LeanMiniscript.Miniscript.Legacy
