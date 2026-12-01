import LeanMiniscript.Extraction.LegacyOrdinaryScriptProofs
import LeanMiniscript.Properties.SaneExecutionResourceProofs

namespace LeanMiniscript.Miniscript.Legacy
open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction LeanMiniscript.Properties


private theorem sizeBound (keys : List PubKey) (last : PubKey) (hash : PubKey → Hash160) :
    nonPushOpCount (compileWithKeyHash hash (keyConjunction keys last)) = keys.length + 1 := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    change nonPushOpCount (.pushData k.bytes :: .op .OP_CHECKSIGVERIFY :: compileWithKeyHash hash (keyConjunction ks last)) = _
    rw [nonPushOpCount_cons, nonPushOpCount_cons, ih]
    simp [isNonPushElement, Nat.add_comm]

private theorem admittedLength {t keys last} (c : Compiled t (keyConjunction keys last)) :
    keys.length + 1 ≤ 201 := by
  have e := c.estimated
  unfold maxSatisfactionOpCount at e
  cases h : (opPathBounds (keyConjunction keys last)).sat with
  | none => simp [h] at e
  | some n =>
    simp [h, compileForResourceAnalysis, sizeBound] at e
    have := c.opsBound
    change c.satisfactionOps ≤ 201 at this
    omega

private theorem splitGenerated {k rest env w} (sat : Bool)
    (gen : (if sat then satisfy (.and_v (.v (.c (.pk_k k))) rest) env
      else dissatisfy (.and_v (.v (.c (.pk_k k))) rest) env) = some w) :
    ∃ sig tail, env.signatureFor k = some sig ∧
      (if sat then satisfy rest env else dissatisfy rest env) = some tail ∧ w = tail ++ [sig] := by
  have decomp : ∃ left right, satisfy (.v (.c (.pk_k k))) env = some left ∧
      (if sat then satisfy rest env else dissatisfy rest env) = some right ∧ w = Witness.combine left right := by
    cases sat
    · exact CandidateResult.combine_usableWitness_iff.mp (CandidateResult.markNonCanonical_usableWitness_iff.mp gen)
    · exact CandidateResult.combine_usableWitness_iff.mp gen
  obtain ⟨left, right, first, second, rfl⟩ := decomp
  cases sel : env.signatureFor k with
  | none => simp [sel] at first
  | some sig =>
    simp [sel, List.singleton] at first
    exact ⟨sig, right, rfl, second, by simp [← first, Witness.combine]⟩

private theorem generatedLength (keys : List PubKey) (last : PubKey) (sat : Bool) (env : SatEnv) {w}
    (gen : (if sat then satisfy (keyConjunction keys last) env
      else dissatisfy (keyConjunction keys last) env) = some w) : w.length = keys.length + 1 := by
  induction keys generalizing w with
  | nil =>
    cases sat <;> cases sel : env.signatureFor last <;>
      simp_all [keyConjunction, List.singleton] <;> subst w <;> rfl
  | cons k ks ih =>
    obtain ⟨_, _, _, tail, rfl⟩ := splitGenerated sat gen
    simp [ih tail]

private def keyStep (verify : Bool) (key : PubKey) : Script :=
  [.pushData key.bytes, .op (if verify then .OP_CHECKSIGVERIFY else .OP_CHECKSIG)]

private def initial (xs : Stack) (op : Nat) : RuntimeState :=
  { stack := xs, altStack := [], weight := 0, operationCount := op }

/-- Invert one successful key instruction on an arbitrary competitor stack.
CONST_SCRIPTCODE and encoding errors pass through pkCheck before Boolean
truth is inspected. -/
private theorem stepResult {t root} (s : Spend t root) (verify : Bool) (k : PubKey)
    (small : k.bytes.size ≤ 520) (xs : Stack) (op : Nat) :
    runSegment ⟨s.oracles .base,s.compiled.bytes⟩ s.flags.script s.context
      (keyStep verify k) (initial xs op) =
      if 1000 < xs.length + 1 then .error (.script .stackSize)
      else if 201 < op + 1 then .error (.script .opCount)
      else match xs with
      | [] => .error (.script .stackUnderflow)
      | sig :: tail =>
        match pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes with
        | .error e => .error (.script e)
        | .ok value =>
          if verify && !value then .error (.script .checkSigVerify)
          else .ok (initial (if verify then tail else boolToElement value :: tail) (op + 1)) := by
  have base : s.context.sigVersion = .base := rfl
  have ctx : {s.context with sigVersion := .base, taproot := none} = s.context := rfl
  cases xs with
  | nil =>
    cases verify <;> by_cases exhausted : 201 < op + 1 <;>
      simp +decide [initial, keyStep, runSegment, runtimeStep, chargeOperations, chargedOperationCount,
        opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
        executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
        evaluate, checkRuntimeStack, base, maxOpsPerScript, maxStackSize, maxScriptElementSize,
        Nat.not_lt.mpr small, exhausted, bind, Except.bind, Except.map, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  | cons sig tail =>
    cases deleted : coreFindAndDelete s.compiled.bytes (coreSignaturePush sig) with
    | mk code count =>
      generalize got : checkSigWithEncoding (s.oracles .base code).checkSig (s.oracles .base code).checkSchnorrSig
        s.flags.script s.context sig k.bytes = answer
      have finish (room : ¬ 1000 < tail.length + 1 + 1) : ¬ 1000 < tail.length + 1 ∧ ¬ 1000 < tail.length := by omega
      cases verify <;> by_cases room : 1000 < tail.length + 1 + 1 <;> by_cases exhausted : 201 < op + 1
      all_goals try have ⟨room1, room0⟩ := finish (by assumption)
      all_goals
        simp +decide [initial, keyStep, runSegment, runtimeStep, chargeOperations, chargedOperationCount,
          opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
          executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
          evaluate, checkRuntimeStack, base, maxOpsPerScript, maxStackSize, maxScriptElementSize, pkCheck, deleted, ctx,
          Nat.not_lt.mpr small, exhausted, room, got, bind, Except.bind, Except.map, pure, Except.pure, throw,
          throwThe, MonadExceptOf.throw]
      all_goals
        by_cases deletedForbidden : 0 < count ∧ s.flags.script.constScriptCode = true
        · simp [deletedForbidden]
        · simp [deletedForbidden, got]
          cases answer with
          | error => rfl
          | ok value => cases value <;> simp_all <;> rw [if_neg (by omega)]

/-- The generated signature or empty vector gives the selected boolean
under BASE encoding, deletion and the transaction verifier. -/
theorem generated_pk_check {t root} (s : Spend t root) (run : Run s) (k : PubKey)
    (member : k ∈ root.keys) (value : Bool) (sig : ByteArray)
    (selected : if value then s.env.signatureFor k = some sig else sig = falseElement) :
    pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes = .ok value := by
  have clean : coreFindAndDelete s.compiled.bytes (coreSignaturePush sig) = (s.compiled.bytes,0) := by
    cases value
    · exact run.scriptCode sig (.inl selected)
    · exact run.scriptCode sig (.inr ⟨k,member,selected⟩)
  have checked : checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
      (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig k.bytes = .ok value := by
    cases value with
    | true =>
      obtain ⟨valid, enc⟩ := run.signature k member sig selected
      have ok := (pk_transaction_iff s.tx s.i.val s.amount s.flags.script s.context
        s.compiled.bytes sig k.bytes).mpr (by simp [clean, valid, enc])
      simpa [pkCheck, clean, Spend.context, Spend.oracles] using ok
    | false =>
      change sig = falseElement at selected
      subst sig
      exact checkSigWithEncoding_empty (ctx := s.context) (run.emptyEncoding k member) rfl
  simpa [pkCheck, clean, Spend.context] using checked

/-- A selected transaction signature consumes one slot in a fused guard.
The final CHECKSIG leaves the Boolean result in place. -/
private theorem keyStep_ok {t root} (s : Spend t root) (run : Run s) (k : PubKey)
    (member : k ∈ root.keys) (small : k.bytes.size ≤ 520) (value verify : Bool) (sig : ByteArray)
    (selected : if value then s.env.signatureFor k = some sig else sig = falseElement)
    (live : verify = true → value = true) (tail : Stack) (op : Nat)
    (room : tail.length + 2 ≤ 1000) (budget : op + 1 ≤ 201) :
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context (keyStep verify k)
      {stack := sig :: tail, altStack := [], weight := 0, operationCount := op} =
      .ok { stack := if verify then tail else boolToElement value :: tail
            altStack := [], weight := 0, operationCount := op + 1 } := by
  change runSegment _ _ _ _ (initial _ _) = _
  rw [stepResult s verify k small, if_neg (by simp only [List.length_cons]; omega), if_neg (Nat.not_lt.mpr budget)]
  simp only [generated_pk_check s run k member value sig selected]
  cases verify <;> cases value <;> simp_all [initial]

private theorem shortKey (k : PubKey) (ok : KeyEncoding.validatePublicKey k.bytes = true) :
    k.bytes.size ≤ 520 := by
  have h := compiled_push_bound (f := .c (.pk_k k)) ok (.pushData k.bytes) (by simp [compileConcrete, compileWithKeyHash])
  exact Nat.le_trans h (by decide : 65 ≤ 520)

/-- The complete CHECKSIG result inside active parent conditionals, for an
arbitrary competitor stack. Failed encodings and scriptCode deletion errors
propagate from the actual BASE checker. -/
theorem pk_active_result {t root} (s : Spend t root) (k : PubKey) (valid : KeyEncoding.validatePublicKey k.bytes = true)
    (st : RuntimeState) (active : st.conditions.all id = true)
    (room : st.stack.length + st.altStack.length + 1 ≤ 1000) (budget : st.operationCount + 1 ≤ 201) :
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context (compileConcrete (.c (.pk_k k))) st =
      (match st.stack with
      | [] => .error (.script .stackUnderflow)
      | sig :: tail => match pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes with
        | .error e => .error (.script e)
        | .ok v => .ok {st with stack := boolToElement v :: tail, operationCount := st.operationCount + 1}) := by
  have ctx : {s.context with sigVersion := .base, taproot := none} = s.context := rfl
  have width := shortKey k valid
  cases st with
  | mk xs alt cs weight op =>
    cases xs with
    | nil =>
      dsimp at active budget room
      change runSegment _ _ _ [.pushData k.bytes, .op .OP_CHECKSIG] _ = _
      simp +decide [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
        ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
        ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
        active, show s.context.sigVersion = .base from rfl, maxOpsPerScript, maxStackSize, maxScriptElementSize,
        Nat.not_lt.mpr budget, Nat.not_lt.mpr width, show ¬1000 < 1 + alt.length by omega,
        bind, Except.bind, Except.map, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    | cons sig tail =>
      cases del : coreFindAndDelete s.compiled.bytes (coreSignaturePush sig) with
      | mk code n =>
        generalize ck : checkSigWithEncoding (s.oracles .base code).checkSig (s.oracles .base code).checkSchnorrSig
          s.flags.script s.context sig k.bytes = answer
        change runSegment _ _ _ [.pushData k.bytes, .op .OP_CHECKSIG] _ = _
        dsimp at active room budget
        by_cases stop : 0 < n ∧ s.flags.script.constScriptCode = true <;> cases answer <;>
          simp +decide [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
            ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
            ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
            active, show s.context.sigVersion = .base from rfl, maxOpsPerScript, maxStackSize, maxScriptElementSize,
            Nat.not_lt.mpr budget, Nat.not_lt.mpr width, show ¬1000 < tail.length + 1 + 1 + alt.length by omega,
            show ¬1000 < tail.length + 1 + alt.length by omega, pkCheck, del, ctx, ck, stop,
            bind, Except.bind, Except.map, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem pkCheck_false_empty {t f} (s : Spend t f) {b : ByteArray} {j : PubKey} (nullFail : s.flags.script.nullFail = true)
    (failed : pkCheck s.flags.script s.context s.oracles s.compiled.bytes b j.bytes = .ok false) : b = falseElement := by
  by_contra nonempty
  have rejects : ¬nullFailSatisfied s.flags.script [b] := by
    simpa [nullFailSatisfied, nullFail, show falseElement = ByteArray.empty from rfl] using nonempty
  cases del : coreFindAndDelete s.compiled.bytes (coreSignaturePush b) with
  | mk code count =>
    simp only [pkCheck, del] at failed
    split at failed
    · contradiction
    cases enc : checkSigEncodingFor s.flags.script .base b j.bytes with
    | error => simp [checkSigWithEncoding, enc] at failed
    | ok u =>
      cases u
      cases raw : (s.oracles .base code).checkSig b j.bytes s.context.sigHash <;>
        simp [checkSigWithEncoding, checkedVerifySigFor, enc, raw, rejects] at failed

/-- A PK child in its parent's BASE script accepts an arbitrary stack. The
two bounds cover its key push and its single charged CHECKSIG. -/
theorem pk_segment_result {t root} (s : Spend t root) (k : PubKey)
    (allowed : KeyEncoding.validatePublicKey k.bytes = true) (stack : Stack) (op : Nat)
    (room : stack.length + 1 ≤ 1000) (budget : op + 1 ≤ 201) :
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context
      (compileConcrete (.c (.pk_k k)))
      {stack, altStack := [], weight := 0, operationCount := op} =
      (match stack with
      | [] => .error (.script .stackUnderflow)
      | sig :: tail => match pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes with
        | .error e => .error (.script e)
        | .ok value => .ok {stack := boolToElement value :: tail, altStack := [], weight := 0,
                            operationCount := op + 1}) := by
  have h := pk_active_result s k allowed (initial stack op) rfl (by simpa [initial] using room) budget
  cases stack <;> exact h

/-- Execute a generated PK child against its enclosing BASE scriptCode, with
the remaining arguments below its signature and the parent's operation count. -/
theorem generated_pk_segment {t root} (s : Spend t root) (run : Run s) (k : PubKey)
    (member : k ∈ root.keys) (allowed : KeyEncoding.validatePublicKey k.bytes = true)
    (value : Bool) (sig : ByteArray)
    (selected : if value then s.env.signatureFor k = some sig else sig = falseElement)
    (tail : Stack) (op : Nat) (room : tail.length + 2 ≤ 1000) (budget : op + 1 ≤ 201) :
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context
      (compileConcrete (.c (.pk_k k)))
      {stack := sig :: tail, altStack := [], weight := 0, operationCount := op} =
      .ok {stack := boolToElement value :: tail, altStack := [], weight := 0, operationCount := op + 1} :=
  keyStep_ok s run k member (shortKey k allowed) value false sig selected (by simp) tail op room budget

private theorem keyConjunctionSegment {t root} (s : Spend t root) (run : Run s) (keys : List PubKey)
    (last : PubKey) (sat : Bool) {args : Witness}
    (gen : (if sat then satisfy (keyConjunction keys last) s.env else dissatisfy (keyConjunction keys last) s.env) = some args)
    (allowed : fragmentAllowed (keyConjunction keys last) = true)
    (members : ∀ k ∈ (keyConjunction keys last).keys, k ∈ root.keys) (op : Nat)
    (budget : op + (keys.length + 1) ≤ 201) :
    runSegment ⟨s.oracles .base,s.compiled.bytes⟩ s.flags.script s.context (compileConcrete (keyConjunction keys last))
      {stack := args.reverse, altStack := [], weight := 0, operationCount := op} =
      .ok {stack := [boolToElement sat], altStack := [], weight := 0, operationCount := op + (keys.length + 1)} := by
  induction keys generalizing op args with
  | nil =>
    have mem := members last (by simp [keyConjunction, CoreFragment.keys])
    have small := shortKey last allowed
    cases sat
    · change dissatisfy (.c (.pk_k last)) s.env = some args at gen
      simp only [dissatisfy_c_pk_k, Option.some.injEq] at gen
      subst args
      exact keyStep_ok s run last mem small false false falseElement rfl (by decide) [] op (by decide) budget
    · change satisfy (.c (.pk_k last)) s.env = some args at gen
      cases sel : s.env.signatureFor last with
      | none => simp [sel] at gen
      | some sig =>
        simp [sel, List.singleton] at gen
        subst args
        exact keyStep_ok s run last mem small true false sig sel (by decide) [] op (by decide) budget
  | cons k ks ih =>
    obtain ⟨sig, tail, sel, rest, rfl⟩ := splitGenerated sat gen
    have kMem : k ∈ root.keys := members k (by simp [keyConjunction, CoreFragment.keys])
    have subset : ∀ j ∈ (keyConjunction ks last).keys, j ∈ root.keys := fun j m =>
      members j (by simp [keyConjunction, CoreFragment.keys, m])
    obtain ⟨keyOK, restOK⟩ := Bool.and_eq_true_iff.mp allowed
    have tailLen := generatedLength ks last sat s.env rest
    simp only [List.length_cons] at budget
    have prefixRun := keyStep_ok s run k kMem (shortKey k keyOK) true true sig sel (fun _ => rfl)
      tail.reverse op (by simp; omega) (by omega)
    change runSegment _ _ _ (keyStep true k ++ compileConcrete (keyConjunction ks last)) _ = _
    rw [runSegment_append]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [prefixRun]
    simpa [Except.bind, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih rest restOK subset (op + 1) (by omega)

/-- The usable candidate of any chain of verified keys executes to its
selected Boolean, on the exact BASE input and redeem script. -/
theorem keyConjunction_verdict {t keys last} (s : Spend t (keyConjunction keys last))
    (run : Run s) (key : CoreKeyPathChecker) (sat : Bool) {args : Witness} (fr : s.Framed args)
    (gen : (if sat then satisfy (keyConjunction keys last) s.env
      else dissatisfy (keyConjunction keys last) s.env) = some args) :
    s.verdict key args = if sat then .ok () else .error (.script .evalFalse) := by
  rw [compiled_segment_verdict s key args fr run.p2sh, ← TransactionOracleTrace.family_eq_spec]
  have result := keyConjunctionSegment s run keys last sat gen s.compiled.allowed
    (fun _ m => m) 0 (by simpa using admittedLength s.compiled)
  unfold Spend.oracles at result
  rw [result]
  cases sat <;> simp [finishSegment, Except.bind, stackVerdict, requireTruthy, bind]
  rfl

private theorem keyConjunction_claims {t keys last} (s : Spend t (keyConjunction keys last))
    (run : Run s) (key : CoreKeyPathChecker) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  refine ⟨fun _ fr gen => keyConjunction_verdict s run key true fr (satisfyFinal_some_satisfy gen),
    fun _ fr gen => keyConjunction_verdict s run key false fr gen, ?_⟩
  intro args fr generated e failed
  rcases generated with sat | dsat
  · rw [keyConjunction_verdict s run key true fr sat] at failed
    contradiction
  · rw [keyConjunction_verdict s run key false fr dsat] at failed
    cases failed
    rfl

private theorem disclosed (keys : List PubKey) (last : PubKey) (env : SatEnv) {args}
    (gen : satisfy (keyConjunction keys last) env = some args) :
    ∀ b ∈ args, ∃ k ∈ (keyConjunction keys last).keys, env.signatureFor k = some b := by
  induction keys generalizing args with
  | nil =>
    cases sel : env.signatureFor last with
    | none => simp [keyConjunction, sel] at gen
    | some sig =>
      simp [keyConjunction, sel, List.singleton] at gen
      subst args
      simpa [keyConjunction, CoreFragment.keys] using sel
  | cons k ks ih =>
    obtain ⟨sig, tail, selected, rest, rfl⟩ := splitGenerated true gen
    intro b mem
    rcases List.mem_append.mp mem with prev | endSig
    · obtain ⟨j, jm, js⟩ := ih rest b prev
      exact ⟨j, by simp [keyConjunction, CoreFragment.keys, jm], js⟩
    · have eq : b = sig := by simpa using endSig
      exact ⟨k, by simp [keyConjunction, CoreFragment.keys], eq ▸ selected⟩

private abbrev finishSpend {t root} (s : Spend t root) (result : Except CoreVerificationError RuntimeState) :=
  (result.bind finishSegment).bind (stackVerdict s.flags)

private theorem recoverKeys {t root} (s : Spend t root) (clean : s.flags.cleanStack = true)
    (keys : List PubKey) (last : PubKey) {args : Witness} (gen : satisfy (keyConjunction keys last) s.env = some args)
    (allowed : fragmentAllowed (keyConjunction keys last) = true)
    (members : ∀ k ∈ (keyConjunction keys last).keys, k ∈ root.keys) (xs : Stack) (op : Nat)
    (known : ∀ b ∈ xs, ∀ j ∈ root.keys, pkCheck s.flags.script s.context s.oracles s.compiled.bytes b j.bytes = .ok true →
      s.env.signatureFor j = some b)
    (ok : finishSpend s (runSegment ⟨s.oracles .base,s.compiled.bytes⟩ s.flags.script s.context
      (compileConcrete (keyConjunction keys last)) (initial xs op)) = .ok ()) : xs = args.reverse := by
  induction keys generalizing args xs op with
  | nil =>
    change finishSpend _ (runSegment _ _ _ (keyStep false last) _) = _ at ok
    rw [stepResult s false last (shortKey last allowed)] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases xs with
    | nil => contradiction
    | cons sig extra =>
      cases ck : pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig last.bytes with
      | error e => simp [ck, finishSpend, Except.bind] at ok
      | ok v =>
        cases v
        · simp [ck, finishSpend, initial, finishSegment, stackVerdict, requireTruthy, bind, Except.bind] at ok
        · have lookup := known sig (.head _) last (members last (by simp [keyConjunction, CoreFragment.keys])) ck
          simp [keyConjunction, lookup, List.singleton] at gen
          subst args
          cases extra with
          | nil => rfl
          | cons a as =>
            simp +decide [ck, finishSpend, initial, finishSegment, stackVerdict, requireTruthy, bind, Except.bind,
              clean, throw, throwThe, MonadExceptOf.throw] at ok
  | cons k ks ih =>
    obtain ⟨sig, tail, selected, rest, rfl⟩ := splitGenerated true gen
    obtain ⟨keyOK, restOK⟩ := Bool.and_eq_true_iff.mp allowed
    change finishSpend _ (runSegment _ _ _ (keyStep true k ++ compileConcrete (keyConjunction ks last)) _) = _ at ok
    rw [runSegment_append, stepResult s true k (shortKey k keyOK)] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    cases xs with
    | nil => contradiction
    | cons b bs =>
      cases ck : pkCheck s.flags.script s.context s.oracles s.compiled.bytes b k.bytes with
      | error e => simp [ck, finishSpend, Except.bind] at ok
      | ok v =>
        cases v
        · simp [ck, finishSpend, Except.bind] at ok
        · have lookup := known b (.head _) k (members k (by simp [keyConjunction, CoreFragment.keys])) ck
          have same := Option.some.inj (lookup.symm.trans selected)
          obtain rfl := same
          have recovered := ih rest restOK (fun j m => members j (by simp [keyConjunction, CoreFragment.keys, m]))
            bs (op+1) (fun a m => known a (.tail _ m)) (by simpa only [ck, Bool.not_true, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, Except.bind] using ok)
          simp [recovered]

theorem conjunctionStandardCanonicalNonMalleability (t : Target) : Obligation .conjunction t .standardCanonicalNonMalleability := by
  rintro _ ⟨keys,last,rfl⟩ s run key
  intro args other _ frame _ policy gen reuse accepted
  have selected := satisfyFinal_some_satisfy gen
  rw [compiled_segment_verdict s key other frame run.p2sh, ← TransactionOracleTrace.family_eq_spec] at accepted
  have known (b) (hb : b ∈ other.reverse) (j) (hj : j ∈ (keyConjunction keys last).keys)
      (ck : pkCheck s.flags.script s.context s.oracles s.compiled.bytes b j.bytes = .ok true) :
      s.env.signatureFor j = some b := by
    have hm := List.mem_reverse.mp hb
    obtain ⟨guard, _, valid⟩ := (pk_transaction_iff ..).mp ck
    rw [LegacyDeletion.unchanged_of_zero _ _ (guard policy.constScriptCode)] at valid
    obtain ⟨k, hk, lookup⟩ := disclosed keys last s.env selected b (reuse.signature b hm j hj valid)
    have eq := reuse.uniqueKey b hm j hj k hk valid (run.signature k hk b lookup).1
    exact eq ▸ lookup
  have eq := recoverKeys s policy.cleanStack keys last selected s.compiled.allowed (fun _ m => m)
    other.reverse 0 known accepted
  exact congrArg s.scriptSig (by simpa using congrArg List.reverse eq)

theorem conjunctionSatisfaction (t : Target) : Obligation .conjunction t .satisfaction := by
  rintro _ ⟨_, _, rfl⟩ s run key
  exact (keyConjunction_claims s run key).1

theorem conjunctionDissatisfaction (t : Target) : Obligation .conjunction t .dissatisfaction := by
  rintro _ ⟨_, _, rfl⟩ s run key
  exact (keyConjunction_claims s run key).2.1

theorem conjunctionResourceLimits (t : Target) : Obligation .conjunction t .resourceLimits := by
  rintro _ ⟨_, _, rfl⟩ s run key
  exact (keyConjunction_claims s run key).2.2

end LeanMiniscript.Miniscript.Legacy
