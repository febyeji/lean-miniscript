import LeanMiniscript.Extraction.LegacyExecutionFrameProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- PK leaves joined by BOOLAND and BOOLOR. The a: wrapper saves the left
result while a right subtree of arbitrary arity consumes its arguments. -/
inductive KeyBooleanTree : CoreFragment → Prop where
  | pk (k : PubKey) : KeyBooleanTree (.c (.pk_k k))
  | andB {l r} : KeyBooleanTree l → KeyBooleanTree r → KeyBooleanTree (.and_b l (.a r))
  | orB {l r} : KeyBooleanTree l → KeyBooleanTree r → KeyBooleanTree (.or_b l (.a r))

private def combineFragment (either : Bool) (l r : CoreFragment) : CoreFragment :=
  if either then .or_b l (.a r) else .and_b l (.a r)

private abbrev row (f : CoreFragment) (env : SatEnv) (sat : Bool) :=
  if sat then satisfy f env else dissatisfy f env

private def combineBool (either a b : Bool) : Bool := if either then a || b else a && b

/-- The usable rows for a successful disjunction have exactly one true
child. All other Boolean projections select two equal child bits. -/
def BooleanSelection (either sat a b : Bool) : Prop :=
  if either && sat then (a = true ∧ b = false) ∨ (a = false ∧ b = true) else a = sat ∧ b = sat

theorem booleanRows {l r env w} (either sat : Bool)
    (gen : generatedRow env (if either then .or_b l r else .and_b l r) sat = some w) :
    ∃ a b u v, generatedRow env l a = some u ∧ generatedRow env r b = some v ∧
      BooleanSelection either sat a b ∧ w = Witness.combine u v := by
  have overcomplete {a : CandidateResult} (h : a.markOvercomplete.usableWitness? = some w) : False :=
    (CandidateResult.supports_markOvercomplete a (fun _ => False)).of_usableWitness h
  cases either <;> cases sat
  · rcases CandidateResult.select_usableWitness_cases gen with h | h
    · rcases CandidateResult.select_usableWitness_cases h with sub | sub
      · obtain ⟨u,v,x,y,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp sub
        exact ⟨false,false,u,v,x,y,⟨rfl,rfl⟩,rfl⟩
      · exact (overcomplete sub).elim
    · exact (overcomplete h).elim
  · obtain ⟨u,v,x,y,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
    exact ⟨true,true,u,v,x,y,⟨rfl,rfl⟩,rfl⟩
  · obtain ⟨u,v,x,y,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
    exact ⟨false,false,u,v,x,y,⟨rfl,rfl⟩,rfl⟩
  · rcases CandidateResult.select_usableWitness_cases gen with h | h
    · rcases CandidateResult.select_usableWitness_cases h with sub | sub
      · obtain ⟨u,v,x,y,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp sub
        exact ⟨true,false,u,v,x,y,.inl ⟨rfl,rfl⟩,rfl⟩
      · obtain ⟨u,v,x,y,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp sub
        exact ⟨false,true,u,v,x,y,.inr ⟨rfl,rfl⟩,rfl⟩
    · exact (overcomplete h).elim

private theorem splitRows {l r env w} (either sat : Bool)
    (gen : row (combineFragment either l r) env sat = some w) :
    ∃ a b u v, row l env a = some u ∧ row r env b = some v ∧
      combineBool either a b = sat ∧ w = Witness.combine u v := by
  obtain ⟨a, b, u, v, hu, hv, bits, eq⟩ := booleanRows (l := l) (r := .a r) either sat gen
  refine ⟨a, b, u, v, hu, ?_, ?_, eq⟩
  · cases b <;> exact hv
  · cases either <;> cases sat <;> cases a <;> cases b <;> simp_all [BooleanSelection, combineBool]

private theorem combineCost (either : Bool) (l r : CoreFragment) :
    staticOpCount (combineFragment either l r) = staticOpCount l + staticOpCount r + 3 := by
  cases either <;> simp [staticOpCount, combineFragment, compileConcrete, compileWithKeyHash, nonPushOpCount_eq_map_sum,
    isNonPushElement] <;> omega

private abbrev frame (st : RuntimeState) (stack alt : Stack) (op : Nat) : RuntimeState :=
  {st with stack, altStack := alt, operationCount := op}

private abbrev segment {t f} (s : Spend t f) :=
  runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context

theorem BaseFrame.checkSig {t root} (s : Spend t root) (run : Run s) (k : PubKey)
    (km : k ∈ root.keys)
    (sig : ByteArray) (v : Bool) (sel : if v then s.env.signatureFor k = some sig else sig = falseElement)
    (verify : Bool) (verified : verify = true → v = true) :
    BaseFrame s [.op (if verify then .OP_CHECKSIGVERIFY else .OP_CHECKSIG)]
      [k.bytes, sig] (if verify then [] else [boolToElement v]) 1 2 := by
  intro st active room fits
  have ck := generated_pk_check s run k km v sig sel
  obtain ⟨code, count, deleted⟩ : ∃ code count,
      coreFindAndDelete s.compiled.bytes (coreSignaturePush sig) = (code, count) := by
    exact ⟨_, _, rfl⟩
  simp only [pkCheck, deleted] at ck
  split at ck
  · contradiction
  rename_i guard
  have ctx : {s.context with sigVersion := .base, taproot := none} = s.context := rfl
  rw [ctx] at ck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
  cases verify
  all_goals try have value := verified rfl
  all_goals simp_all +decide only [↓reduceIte, List.nil_append, List.cons_append]
  all_goals simp +decide [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, deleted, runtimeInstruction,
    executeRuntimeElement, ScriptElement.underTimelockFlags, prepareValidationWeight,
    evaluate, checkRuntimeStack, show s.context.sigVersion = .base from rfl,
    maxOpsPerScript, maxStackSize, active, Nat.not_lt.mpr fits,
    show ¬1000 < st.stack.length + 1 + st.altStack.length by omega, guard, ck,
    show ¬1000 < st.stack.length + st.altStack.length by omega,
    bind, Except.bind, Except.map, pure, Except.pure]

theorem BaseFrame.push {t root} (s : Spend t root) (b : ByteArray) (small : b.size ≤ 520) :
    BaseFrame s [.pushData b] [] [b] 0 1 := by
  intro st active room fits
  simp [runSegment, runtimeStep, chargeOperations, ScriptCodeOracles.forStep,
    removeSignatures, runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize,
    prepareValidationWeight, evaluate, checkRuntimeStack, show s.context.sigVersion = .base from rfl,
    active, maxStackSize, maxScriptElementSize, Nat.not_lt.mpr small,
    show ¬1000 < st.stack.length + 1 + st.altStack.length by omega, bind, Except.bind, pure, Except.pure]

theorem BaseFrame.pk {t root} (s : Spend t root) (run : Run s) (k : PubKey)
    (km : k ∈ root.keys) (valid : KeyEncoding.validatePublicKey k.bytes = true)
    (sig : ByteArray) (v : Bool) (sel : if v then s.env.signatureFor k = some sig else sig = falseElement)
    (verify : Bool) (verified : verify = true → v = true) :
    BaseFrame s (compileConcrete (if verify then .v (.c (.pk_k k)) else .c (.pk_k k)))
      [sig] (if verify then [] else [boolToElement v]) 1 2 := by
  have small := compiled_push_bound (f := .c (.pk_k k)) valid (.pushData k.bytes) (by
    simp [compileConcrete, compileWithKeyHash])
  change k.bytes.size ≤ 65 at small
  have pushed := (BaseFrame.push s k.bytes (by omega)).suffix [sig]
  have frame := pushed.append (BaseFrame.checkSig s run k km sig v sel verify verified)
  cases verify <;> exact frame

private theorem toAlt {t f} (s : Spend t f) (st : RuntimeState) (b : ByteArray)
    (active : st.conditions.all id = true) (room : st.stack.length + (st.altStack.length + 1) ≤ 1000)
    (fits : st.operationCount + 1 ≤ 201) :
    segment s [.op .OP_TOALTSTACK] {st with stack := b :: st.stack} =
      .ok (frame st st.stack (b :: st.altStack) (st.operationCount+1)) := by
  simp [segment, runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
    show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, maxScriptElementSize,
    Nat.not_lt.mpr fits, Nat.not_lt.mpr room, frame, bind, Except.bind, Except.map, pure, Except.pure]

private theorem fromAlt {t f} (s : Spend t f) (st : RuntimeState) (b : ByteArray)
    (active : st.conditions.all id = true) (room : st.stack.length + 1 + st.altStack.length ≤ 1000)
    (fits : st.operationCount + 1 ≤ 201) :
    segment s [.op .OP_FROMALTSTACK] {st with altStack := b :: st.altStack} =
      .ok (frame st (b :: st.stack) st.altStack (st.operationCount+1)) := by
  simp [segment, runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
    show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, maxScriptElementSize,
    Nat.not_lt.mpr fits, Nat.not_lt.mpr room, frame, bind, Except.bind, Except.map, pure, Except.pure]

/-- The a: wrapper carries an arbitrary saved value across its B child on
the altstack. The saved value is restored above the child's result. -/
theorem BaseFrame.alt {t root x args b ops peak} {s : Spend t root}
    (child : BaseFrame s (compileConcrete x) args [b] ops peak) (saved : ByteArray) :
    BaseFrame s (compileConcrete (.a x)) (saved :: args) [saved, b] (ops + 2)
      (max (peak + 1) (max (args.length + 1) 2)) := by
  intro st active room fits
  have start := toAlt s {st with stack := args ++ st.stack} saved active (by simp; omega) (by dsimp; omega)
  have run := child {st with altStack := saved :: st.altStack, operationCount := st.operationCount + 1}
    active (by simp; omega) (by dsimp; omega)
  have finish := fromAlt s {st with stack := b :: st.stack, operationCount := st.operationCount + 1 + ops}
    saved active (by simp; omega) (by dsimp; omega)
  change runSegment _ _ _ (([.op .OP_TOALTSTACK] ++ compileConcrete x) ++ [.op .OP_FROMALTSTACK]) _ = _
  dsimp only [segment, frame, List.cons_append, List.nil_append] at start run finish
  rw [runSegment_append, runSegment_append]
  simp only [List.cons_append, List.nil_append, start, Except.bind, run, finish]
  congr 2
  omega

private theorem binary {t f} (s : Spend t f) (st : RuntimeState) (either a b : Bool)
    (active : st.conditions.all id = true) (room : st.stack.length + 1 + st.altStack.length ≤ 1000)
    (fits : st.operationCount + 1 ≤ 201) :
    segment s [.op (if either then .OP_BOOLOR else .OP_BOOLAND)]
        {st with stack := boolToElement a :: boolToElement b :: st.stack} =
      .ok (frame st (boolToElement (combineBool either a b) :: st.stack) st.altStack (st.operationCount+1)) := by
  have rep (v : Bool) : boolToElement v = scriptNat v.toNat := by cases v <;> rfl
  have small (v : Bool) : v.toNat < maxArithmeticScriptNatExclusive := by cases v <;> decide
  have dec : decodeBinaryScriptNums s.flags.script (boolToElement a) (boolToElement b) = .ok ((a.toNat : Int), (b.toNat : Int)) := by
    simp [rep, decodeBinaryScriptNums, decodeScriptNum_scriptNat_of_lt (small a), decodeScriptNum_scriptNat_of_lt (small b),
      bind, Except.bind, pure, Except.pure]
  cases either <;>
    simp [segment, runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
      ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
      ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
      show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, maxScriptElementSize,
      Nat.not_lt.mpr fits, Nat.not_lt.mpr room, frame, dec, bind, Except.bind, Except.map, pure, Except.pure] <;>
    cases a <;> cases b <;> rfl

theorem BaseFrame.booleanOp {t root} (s : Spend t root) (order : WStackOrder) (either sat a b : Bool)
    (bits : BooleanSelection either sat a b) :
    BaseFrame s [.op (if either then .OP_BOOLOR else .OP_BOOLAND)] (order.outputs (boolToElement a) (boolToElement b))
      [boolToElement sat] 1 2 := by
  have value : combineBool either a b = sat ∧ combineBool either b a = sat := by
    cases either <;> cases sat <;> cases a <;> cases b <;> simp_all [BooleanSelection, combineBool]
  intro st active room fits
  cases order with
  | savedFirst => simpa [WStackOrder.outputs, frame, segment, value.1] using binary s st either a b active (by omega) fits
  | resultFirst => simpa [WStackOrder.outputs, frame, segment, value.2] using binary s st either b a active (by omega) fits

private def Executes {t root} (s : Spend t root) (f : CoreFragment) (w : Witness) (v : Bool) : Prop :=
  w.length ≤ staticOpCount f ∧ ∀ st : RuntimeState, st.conditions.all id = true →
    st.stack.length + st.altStack.length + 2 * staticOpCount f ≤ 1000 → st.operationCount + staticOpCount f ≤ 201 →
    segment s (compileConcrete f) {st with stack := w.reverse ++ st.stack} =
      .ok (frame st (boolToElement v :: st.stack) st.altStack (st.operationCount + staticOpCount f))

private theorem combineExec {t root} (s : Spend t root) (either a b : Bool) {l r u v}
    (left : Executes s l u a) (right : Executes s r v b) :
    Executes s (combineFragment either l r) (Witness.combine u v) (combineBool either a b) := by
  obtain ⟨ul, lx⟩ := left
  obtain ⟨vl, rx⟩ := right
  constructor
  · simp only [Witness.combine, List.length_append, combineCost]
    omega
  intro st active room fits
  rw [combineCost] at room fits ⊢
  let ls := frame st (v.reverse ++ st.stack) st.altStack st.operationCount
  let rs := frame st st.stack (boolToElement a :: st.altStack) (st.operationCount + staticOpCount l + 1)
  have h₁ := lx ls active (by simp [ls]; omega) (by dsimp [ls, frame]; omega)
  have h₂ := toAlt s (frame ls ls.stack ls.altStack (st.operationCount + staticOpCount l)) (boolToElement a)
    active (by simp [ls]; omega) (by dsimp [frame]; omega)
  have h₃ := rx rs active (by simp [rs]; omega) (by dsimp [rs, frame]; omega)
  let lastOp := st.operationCount + staticOpCount l + 1 + staticOpCount r
  have h₄ := fromAlt s (frame st (boolToElement b :: st.stack) st.altStack lastOp) (boolToElement a)
    active (by simp; omega) (by dsimp [frame,lastOp]; omega)
  have h₅ := binary s (frame st st.stack st.altStack (lastOp + 1)) either a b
    active (by simp; omega) (by dsimp [frame,lastOp]; omega)
  have layout : compileConcrete (combineFragment either l r) = compileConcrete l ++ [.op .OP_TOALTSTACK] ++
      compileConcrete r ++ [.op .OP_FROMALTSTACK] ++ [.op (if either then .OP_BOOLOR else .OP_BOOLAND)] := by
    cases either <;> simp [combineFragment, compileConcrete, compileWithKeyHash, List.append_assoc]
  rw [layout]
  simp only [segment, runSegment_append, Witness.combine, List.reverse_append, List.append_assoc,
    ls, rs, lastOp, frame] at h₁ h₂ h₃ h₄ h₅ ⊢
  rw [h₁]
  simp only [Except.bind]
  rw [runSegment_append, h₂]
  simp only [Except.bind]
  rw [runSegment_append, h₃]
  simp only [Except.bind]
  rw [runSegment_append, h₄]
  simp only [Except.bind]
  rw [h₅]
  congr 2
  omega

private theorem treeExec {t root} (s : Spend t root) (run : Run s) {f : CoreFragment} (tree : KeyBooleanTree f)
    (allowed : fragmentAllowed f = true) (members : ∀ k ∈ f.keys, k ∈ root.keys)
    (sat : Bool) {w} (gen : row f s.env sat = some w) : Executes s f w sat := by
  induction tree generalizing sat w with
  | pk k =>
    obtain ⟨sig, rfl, sel⟩ : ∃ sig, w = [sig] ∧
        (if sat then s.env.signatureFor k = some sig else sig = falseElement) := by
      cases sat <;> cases h : s.env.signatureFor k <;> simp_all [row, List.singleton]
    constructor
    · exact Nat.le_refl 1
    intro st active room fits
    exact BaseFrame.pk s run k (members _ (by simp [CoreFragment.keys])) allowed sig sat sel false (by simp) st active room fits
  | @andB l r _ _ ihl ihr | @orB l r _ _ ihl ihr =>
    first | obtain ⟨a,b,u,v,lu,rv,result,rfl⟩ := splitRows false sat gen
          | obtain ⟨a,b,u,v,lu,rv,result,rfl⟩ := splitRows true sat gen
    obtain ⟨al,ar⟩ := Bool.and_eq_true_iff.mp allowed
    subst sat
    first | apply combineExec s false a b | apply combineExec s true a b
    · exact ihl al (fun k m => members k (by simp [CoreFragment.keys, m])) _ lu
    · exact ihr ar (fun k m => members k (by simp [CoreFragment.keys, m])) _ rv

/-- Compose both generated projections of a Boolean node. Its children
may themselves contain any programs satisfying the two row contracts. -/
theorem StaticRows.boolean {t root l r} (s : Spend t root) (either : Bool)
    (left : StaticRows s l true) (right : StaticRows s r true) :
    StaticRows s (if either then .or_b l (.a r) else .and_b l (.a r)) true := by
  intro sat w gen
  obtain ⟨a, b, u, v, lu, rv, rfl, rfl⟩ := splitRows either sat gen
  exact combineExec s either a b (left a u lu) (right b v rv)

theorem keyBooleanTree_frame {t root f} (s : Spend t root) (run : Run s) (tree : KeyBooleanTree f)
    (allowed : fragmentAllowed f = true) (members : ∀ k ∈ f.keys, k ∈ root.keys) :
    StaticRows s f true := fun sat _ gen => treeExec s run tree allowed members sat gen

/-- The generated sat and dsat of a tree of BOOLAND/BOOLOR key tests have
their exact BASE verdict with canonical argument pushes. -/
theorem keyBooleanTree_verdict {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : KeyBooleanTree f) (sat : Bool) {args : Witness} (fr : s.Framed args)
    (gen : (if sat then satisfy f s.env else dissatisfy f s.env) = some args) :
    s.verdict key args = if sat then .ok () else .error (.script .evalFalse) := by
  obtain ⟨_, exec⟩ := treeExec s run tree s.compiled.allowed (fun _ m => m) sat gen
  obtain ⟨_,_,bound⟩ := consensus_satisfaction_op_bound s.compiled
  rw [← nonPushOpCount_compileForResourceAnalysis, ← nonPushOpCount_compileConcrete] at bound
  have limit : staticOpCount f ≤ 201 := by unfold staticOpCount; omega
  let start : RuntimeState := {stack := [], altStack := [], weight := 0}
  have result := exec start rfl (by dsimp [start]; omega) (by dsimp [start]; omega)
  rw [compiled_segment_verdict s key args fr run.p2sh, ← TransactionOracleTrace.family_eq_spec]
  simp only [start, segment, List.append_nil, Nat.zero_add] at result
  unfold Spend.oracles at result
  rw [result]
  cases sat <;> simp [finishSegment, Except.bind, stackVerdict, requireTruthy, bind]
  rfl

/-- Generated execution discharges the two verdict obligations and the
dynamic resource obligation for both script targets on these trees. -/
theorem keyBooleanTree_claims {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : KeyBooleanTree f) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  refine ⟨fun _ fr gen => keyBooleanTree_verdict s run key tree true fr (satisfyFinal_some_satisfy gen),
    fun _ fr gen => keyBooleanTree_verdict s run key tree false fr gen, ?_⟩
  intro args fr gen e failed
  rcases gen with sat | dsat
  · rw [keyBooleanTree_verdict s run key tree true fr sat] at failed
    contradiction
  · rw [keyBooleanTree_verdict s run key tree false fr dsat] at failed
    cases failed
    rfl

end LeanMiniscript.Miniscript.Legacy
