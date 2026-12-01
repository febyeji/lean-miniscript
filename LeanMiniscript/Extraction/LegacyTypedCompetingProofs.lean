import LeanMiniscript.Extraction.LegacyThresholdRowRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction

private abbrev exec {t root} (s : Spend t root) (code : Script) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) code xs alt s.flags.script s.context

private abbrev Bounded (xs : Stack) := ∀ x ∈ xs, x.size ≤ maxScriptElementSize
private abbrev UnitResult (m : CorrectnessModifiers) (x : StackElement) :=
  m.u = true → ∃ bit, x = boolToElement bit

/- The W input starts with the caller's operand. All other input slots
come from the competitor. -/
private def operands (ty : MiniType) (xs : Stack) := if ty.base = .W then xs.tail else xs

private inductive Effect : MiniType → Stack → Stack → Prop where
  | b {mods} (args rest : Stack) (x : StackElement) (unit : UnitResult mods x) :
      Effect ⟨.B, mods⟩ (args ++ rest) (x :: rest)
  | v {mods} (args rest : Stack) : Effect ⟨.V, mods⟩ (args ++ rest) rest
  | k {mods} (args rest : Stack) (key : StackElement) : Effect ⟨.K, mods⟩ (args ++ rest) (key :: rest)
  | w {mods} (args rest : Stack) (saved x : StackElement) (order : BaseWOutputOrder) (unit : UnitResult mods x) :
      Effect ⟨.W, mods⟩ (saved :: (args ++ rest)) (order.outputs saved x ++ rest)

private theorem Effect.prepend {base m m' xs out} (e : Effect ⟨base,m⟩ xs out) (args : Stack)
    (branch : branchBase base) (unit : m'.u = true → m.u = true) :
    Effect ⟨base,m'⟩ (args ++ xs) out := by
  cases e with
  | b a r x u => simpa [List.append_assoc] using Effect.b (mods := m') (args ++ a) r x (fun h => u (unit h))
  | v a r => simpa [List.append_assoc] using Effect.v (mods := m') (args ++ a) out
  | k a r k => simpa [List.append_assoc] using Effect.k (mods := m') (args ++ a) r k
  | w => contradiction

private def TypedFrame {t root} (s : Spend t root) (f : CoreFragment) (ty : MiniType) : Prop :=
  ∀ ⦃xs alt out bs⦄, Bounded (operands ty xs) → exec s (compileConcrete f) xs alt = .success out bs →
    Effect ty xs out

private theorem Effect.bInv {m xs out} (e : Effect ⟨.B,m⟩ xs out) :
    ∃ args rest x, xs = args ++ rest ∧ out = x :: rest ∧ UnitResult m x := by
  cases e with | b a r x u => exact ⟨a, r, x, rfl, rfl, u⟩

private theorem Effect.wInv {m xs out} (e : Effect ⟨.W,m⟩ xs out) :
    ∃ args rest saved x, ∃ order : BaseWOutputOrder, xs = saved :: (args ++ rest) ∧
      out = order.outputs saved x ++ rest ∧ UnitResult m x := by
  cases e with | w a r saved x o u => exact ⟨a, r, saved, x, o, rfl, rfl, u⟩

private theorem suffixBound {args rest : Stack} (small : Bounded (args ++ rest)) : Bounded rest :=
  fun x h => small x (List.mem_append_right _ h)

/-- Every W child actually evaluated at this position, including its protected
partial sum, argument prefix, returned bit and operand order before OP_ADD. -/
inductive ThresholdTailExecution {t root} (s : Spend t root) (alt : Stack) :
    List CoreFragment → Nat → Stack → Stack → List Bool → List Witness → Prop where
  | nil (n : Nat) (xs : Stack) : ThresholdTailExecution s alt [] n xs xs [] []
  | cons {f fs n w tail rest bit bits blocks} (order : BaseWOutputOrder)
      (step : exec s (compileConcrete f) (scriptNat n :: (Witness.toInitialStack w ++ tail)) alt =
        .success (order.outputs (scriptNat n) (boolToElement bit) ++ tail) alt)
      (later : ThresholdTailExecution s alt fs (n + bit.toNat) tail rest bits blocks) :
      ThresholdTailExecution s alt (f :: fs) n (w.toInitialStack ++ tail) rest (bit :: bits) (w :: blocks)

theorem ThresholdTailExecution.input {t root alt fs n xs rest bits blocks} {s : Spend t root}
    (h : ThresholdTailExecution s alt fs n xs rest bits blocks) :
    xs = (blocks.map Witness.toInitialStack).flatten ++ rest := by
  induction h <;> simp_all [List.append_assoc]

private theorem typedTail {t root k} {s : Spend t root} (fs : List CoreFragment) (small : k < maxArithmeticScriptNatExclusive)
    (frames : ∀ f ∈ fs, ∃ m, TypedFrame s f ⟨.W,m⟩ ∧ m.u = true)
    {n xs alt out bs} (bound : n ≤ maxArithmeticScriptNatExclusive) (bounded : Bounded xs)
    (ok : exec s (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL])
      (scriptNat n :: xs) alt = .success out bs) :
    ∃ rest bits blocks b, ThresholdTailExecution s alt fs n xs rest bits blocks ∧
      out = boolToElement b :: rest ∧ bs = alt ∧ (b = true ↔ n + bits.count true = k) := by
  induction fs generalizing n xs with
  | nil =>
    by_cases eq : scriptNum k = scriptNat n
    · have d := decodeScriptNum_scriptNat_of_lt small false
      rw [show scriptNat k = scriptNat n from eq] at d
      have same := (Int.ofNat.inj (TapscriptWitness.nat_boundary_decode bound d).2).symm
      simp [exec, compileThreshTailWithKeyHash, evaluate, eq] at ok
      exact ⟨_, [], [], true, .nil _ _, ok.1.symm, ok.2.symm, by simp [same]⟩
    · have diff : n ≠ k := by rintro rfl; exact eq rfl
      simp [exec, compileThreshTailWithKeyHash, evaluate, eq] at ok
      exact ⟨_, [], [], false, .nil _ _, ok.1.symm, ok.2.symm, by simp [diff]⟩
  | cons f fs ih =>
    have ev : exec s (compileConcrete f ++ ([.op .OP_ADD] ++
        (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL]))) (scriptNat n :: xs) alt =
        .success out bs := by simpa [compileConcrete, compileThreshTailWithKeyHash, List.append_assoc] using ok
    obtain ⟨mid, aux, child, afterChild⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ev
    obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack child
    obtain ⟨m, frame, unit⟩ := frames f (.head _)
    obtain ⟨args, tail, _, x, order, eq, rfl, u⟩ := (frame (xs := scriptNat n :: xs) bounded child).wInv
    obtain ⟨saved, rfl⟩ := List.cons.inj eq
    subst_vars
    obtain ⟨bit, rfl⟩ := u unit
    obtain ⟨mid, aux, add, later⟩ := evaluate_append_success (.atom (by simp [NonConditional])) afterChild
    obtain ⟨strict, rfl, rfl⟩ := evaluate_add_bit s order bit n bound add
    have next : n + bit.toNat ≤ maxArithmeticScriptNatExclusive := by cases bit <;> simp <;> omega
    obtain ⟨rest, bits, ws, b, trace, rfl, rfl, answer⟩ := ih (fun c h => frames c (.tail _ h)) next (suffixBound bounded) later
    refine ⟨rest, bit :: bits, args.reverse :: ws, b, ?_, rfl, rfl, ?_⟩
    · simpa [Witness.toInitialStack] using ThresholdTailExecution.cons (w := args.reverse) order
        (by simpa [Witness.toInitialStack] using child) trace
    · cases bit <;> simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using answer

/-- On a successful arithmetic decode, testing the number for zero agrees
with testing the original stack element for Script truth. -/
theorem decoded_truth {value : StackElement} {minimal n}
    (dec : decodeScriptNum value minimal maxArithmeticScriptNumBytes = .ok n) :
    castToBool value = (n != 0) := by
  by_cases zero : n = 0
  · subst n
    exact TapscriptRecovery.OrBFalse.decoded_zero_false dec
  · rw [bne_iff_ne.mpr zero]
    exact TapscriptRecovery.WBoolean.decoded_nonzero_truth dec zero

/-- BOOLAND and BOOLOR consume the two decoded numbers in either W stack
order. Their result depends on the truth of each actual operand. -/
theorem evaluate_boolean_operands {o : CryptoOracle} {flags ctx} (disj : Bool) (order : BaseWOutputOrder)
    (a b : StackElement) {rest alt out bs}
    (ok : evaluate o [.op (if disj then .OP_BOOLOR else .OP_BOOLAND)] (order.outputs a b ++ rest) alt flags ctx =
      .success out bs) :
    out = boolToElement (if disj then castToBool a || castToBool b else castToBool a && castToBool b) :: rest ∧
      bs = alt := by
  cases order <;> cases disj
  all_goals simp only [BaseWOutputOrder.outputs, List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte, evaluate] at ok
  all_goals split at ok <;> try contradiction
  all_goals rename_i nums dec
  all_goals obtain ⟨x,y⟩ := nums
  all_goals obtain ⟨dx, dy⟩ := TapscriptWitness.decode_pair_parts dec
  all_goals simpa [decoded_truth dx, decoded_truth dy, Bool.and_comm, Bool.or_comm] using (ExecResult.success.inj ok.symm)

private theorem shortRun {t root} (s : Spend t root) (keep : Bool) (f : CoreFragment) (x : StackElement)
    {rest alt} :
    exec s ((if keep then [.op .OP_IFDUP] else []) ++ [.op .OP_NOTIF] ++ compileConcrete f ++ [.op .OP_ENDIF]) (x :: rest) alt =
      if castToBool x then .success ((if keep then [x] else []) ++ rest) alt else exec s (compileConcrete f) rest alt := by
  have splitBody := splitConditional_balanced_ifThen (suffix := []) (compileConcrete_balancedControlFlow f)
  simp only [List.append_nil] at splitBody
  have min : minimalIfSatisfied s.flags.script s.context.sigVersion x := trivial
  cases keep <;> cases bit : castToBool x <;> simp [exec, evaluate, bit, min] <;>
    split <;> simp_all [ConditionalFrame.select, selectConditionalBranches, evaluate]

/-- Execute or_d or or_c after its guard has returned. A true guard ends
the fragment and a false guard passes the untouched suffix to its sibling. -/
theorem evaluate_shortCircuit_after {t root x y xs alt top rest} {s : Spend t root} (keep : Bool)
    (guard : exec s (compileConcrete x) xs alt = .success (top :: rest) alt) :
    exec s (compileConcrete (shortCircuitFragment keep x y)) xs alt =
      if castToBool top then .success ((if keep then [top] else []) ++ rest) alt
      else exec s (compileConcrete y) rest alt := by
  have code : compileConcrete (shortCircuitFragment keep x y) = compileConcrete x ++
      ((if keep then [.op .OP_IFDUP] else []) ++ [.op .OP_NOTIF] ++ compileConcrete y ++ [.op .OP_ENDIF]) := by
    cases keep <;> simp [shortCircuitFragment, compileConcrete, compileWithKeyHash, List.append_assoc]
  rw [code, exec, evaluate_balanced_append _ _ _ (compileConcrete_balancedControlFlow x)]
  unfold exec at guard
  rw [guard]
  exact shortRun s keep y top

private theorem branchOperands {ty : MiniType} (branch : branchBase ty.base) (xs : Stack) : operands ty xs = xs := by
  cases ty with | mk base m => cases base <;> first | rfl | contradiction

private theorem guardPrefix {t root} (s : Spend t root) (f : CoreFragment) (m : CorrectnessModifiers)
    (frame : TypedFrame s f ⟨.B,m⟩) (suffix : Script) {xs alt out bs}
    (small : Bounded xs) (ok : exec s (compileConcrete f ++ suffix) xs alt = .success out bs) :
    ∃ args rest x, xs = args ++ rest ∧ UnitResult m x ∧ Bounded rest ∧
      exec s suffix (x :: rest) alt = .success out bs := by
  obtain ⟨mid, aux, first, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ok
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack first
  obtain ⟨args, rest, x, rfl, rfl, u⟩ := (frame small first).bInv
  exact ⟨args, rest, x, rfl, u, suffixBound small, last⟩

private theorem typedFrame {t root} (s : Spend t root) (dummy : s.flags.script.nullDummy = true)
    (null : s.flags.script.nullFail = true) {f ty} (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true) :
    TypedFrame s f ty := by
  intro xs alt out bs bounded ok
  cases typed with
  | zero | one =>
    simp [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
    rw [← ok.1]
    first | exact .b [] xs _ (fun _ => ⟨false, rfl⟩) | exact .b [] xs _ (fun _ => ⟨true, rfl⟩)
  | pk_k k =>
    simp [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
    exact ok.1 ▸ Effect.k [] xs k.bytes
  | pk_h k =>
    cases xs with
    | nil => simp [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
    | cons key rest =>
      simp only [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
      split at ok <;> first | contradiction | exact (ExecResult.success.inj ok).1 ▸ Effect.k [key] rest key
  | after n | older n =>
    simp only [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
    repeat' split at ok <;> try contradiction
    all_goals exact (ExecResult.success.inj ok).1 ▸ Effect.b [] xs _ (by intro h; contradiction)
  | sha256 h | ripemd160 h | hash256 h | hash160 h =>
    cases xs with
    | nil => simp [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
    | cons x rest =>
      simp only [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
      repeat' split at ok <;> try contradiction
      all_goals rw [← (ExecResult.success.inj ok).1]
      all_goals first | exact .b [x] rest _ (fun _ => ⟨true, rfl⟩) | exact .b [x] rest _ (fun _ => ⟨false, rfl⟩)
  | d_wrap | or_i | multi_a => contradiction
  | @multi k keys pos bound =>
    simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
    obtain ⟨ss, tail, bit, rfl, rfl, rfl, _, _⟩ := competing_multi_input bound allowed.1.2 rfl dummy null ok
    simpa [List.append_assoc] using Effect.b (args := ss ++ [falseElement]) tail (boolToElement bit) (mods := _)
      (fun _ => ⟨bit, rfl⟩)
  | @and_v x y mx ty tx ty' branch =>
    change Bounded (operands ty xs) at bounded
    rw [branchOperands branch] at bounded
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨mid, aux, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ok
    have left := typedFrame s dummy null tx ax bounded first
    cases left with
    | v args rest =>
      exact (typedFrame s dummy null ty' ay (by simpa [branchOperands branch] using suffixBound bounded) second).prepend args branch id
  | @and_b x y mx my tx ty' | @or_b x y mx my tx _ ty' _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have compose (disj : Bool) (ev : exec s (compileConcrete x ++
        (compileConcrete y ++ [.op (if disj then .OP_BOOLOR else .OP_BOOLAND)])) xs alt = .success out bs) :
        ∃ a rest b, xs = a ++ rest ∧ out = boolToElement b :: rest := by
      obtain ⟨args, input, xval, rfl, _, small, tail⟩ := guardPrefix s x mx (typedFrame s dummy null tx ax) _ bounded ev
      obtain ⟨mid, aux, right, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow y) tail
      obtain ⟨row, rest, _, yval, order, shape, rfl, _⟩ := (typedFrame s dummy null ty' ay (xs := xval :: input) small right).wInv
      obtain ⟨rfl, rfl⟩ := List.cons.inj shape
      obtain ⟨eq, _⟩ := evaluate_boolean_operands disj order _ _ last
      exact ⟨args ++ row, rest, _, by simp [List.append_assoc], eq⟩
    first | change exec s ((compileConcrete x ++ compileConcrete y) ++ [.op .OP_BOOLAND]) xs alt = _ at ok; let disj := false
          | let disj := true
    obtain ⟨args, rest, b, rfl, rfl⟩ := compose disj (by simpa [disj, compileConcrete, compileWithKeyHash, List.append_assoc] using ok)
    exact .b args rest _ (fun _ => ⟨b, rfl⟩)
  | @or_c x y mx my tx _ _ ty' | @or_d x y mx my tx _ _ ty' =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have route (keep : Bool) (ev : exec s (compileConcrete x ++
        ((if keep then [.op .OP_IFDUP] else []) ++ [.op .OP_NOTIF] ++ compileConcrete y ++ [.op .OP_ENDIF]))
        xs alt = .success out bs) :
        ∃ args rest value, xs = args ++ rest ∧ UnitResult mx value ∧ Bounded rest ∧
          (if castToBool value then ExecResult.success ((if keep then [value] else []) ++ rest) alt
           else exec s (compileConcrete y) rest alt) = .success out bs := by
      obtain ⟨a, r, v, shape, unit, small, tail⟩ := guardPrefix s x _ (typedFrame s dummy null tx ax) _ bounded ev
      exact ⟨a, r, v, shape, unit, small, by rwa [shortRun] at tail⟩
    first | change exec s (compileConcrete (.or_c x y)) xs alt = _ at ok; let keep := false
          | let keep := true
    obtain ⟨args, rest, v, rfl, unit, small, step⟩ := route keep (by simpa [keep, compileConcrete, compileWithKeyHash, List.append_assoc] using ok)
    split at step
    · rw [← (ExecResult.success.inj step).1]
      first | exact .v args rest | exact .b (mods := _) args rest v (fun _ => unit (by assumption))
    · exact (typedFrame s dummy null ty' ay small step).prepend args trivial (by simp)
  | @andor x y z mx ty tz tx _ _ hy hz branch eq =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    have ev : exec s (compileConcrete x ++ ([.op .OP_NOTIF] ++ compileConcrete z ++ [.op .OP_ELSE] ++
        compileConcrete y ++ [.op .OP_ENDIF])) xs alt = .success out bs := by
      simpa [compileConcrete, compileWithKeyHash, List.append_assoc] using ok
    change Bounded (operands ty xs) at bounded
    rw [branchOperands branch] at bounded
    obtain ⟨args, rest, v, rfl, _, small, tail⟩ := guardPrefix s x _ (typedFrame s dummy null tx ax) _ bounded ev
    have route := evaluate_conditional (s.oracles .base s.compiled.bytes) s.flags.script s.context (e := .op .OP_NOTIF) rfl
      (compileConcrete z) (some (compileConcrete y)) (compileConcrete_balancedControlFlow z)
      (by simpa using compileConcrete_balancedControlFlow y) [] (v :: rest) alt
    simp only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] at route tail
    have min : minimalIfSatisfied s.flags.script s.context.sigVersion v := trivial
    rw [exec, route] at tail
    cases bit : castToBool v <;> simp [min, ScriptElement.branchChoice, bit] at tail
    · have second := typedFrame s dummy null hz az (by simpa [branchOperands (eq ▸ branch)] using small) tail
      cases ty; cases tz; cases eq
      exact second.prepend args branch (by simp_all)
    · exact (typedFrame s dummy null hy ay (by simpa [branchOperands branch] using small) tail).prepend args branch (by simp_all)
  | c_wrap tx =>
    obtain ⟨mid, aux, first, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow _) ok
    cases typedFrame s dummy null tx allowed bounded first with
    | k args rest key =>
      cases rest with
      | nil => simp [evaluate] at last
      | cons sig tail =>
        simp only [evaluate] at last
        split at last <;> try contradiction
        rename_i bit _
        rw [← (ExecResult.success.inj last).1]
        simpa [List.append_assoc] using Effect.b (mods := _) (args ++ [sig]) tail (boolToElement bit) (fun _ => ⟨bit,rfl⟩)
  | v_wrap tx =>
    obtain ⟨v, inner, _⟩ := evaluate_verify_input (compileConcrete_balancedControlFlow _) ok
    obtain ⟨args, rest, x, rfl, shape, _⟩ := (typedFrame s dummy null tx allowed bounded inner).bInv
    obtain ⟨_, rfl⟩ := List.cons.inj shape
    exact Effect.v args out
  | a_wrap tx =>
    obtain ⟨saved, input, result, rfl, rfl, rfl, child⟩ := evaluate_alt_child ok
    obtain ⟨args, rest, v, rfl, rfl, unit⟩ := (typedFrame s dummy null tx allowed bounded child).bInv
    exact .w args rest saved v .savedFirst unit
  | s_wrap tx one =>
    obtain ⟨saved, arg, tail, v, rfl, rfl, rfl, child⟩ := evaluate_swap_child (.s_wrap tx one) allowed ok
    obtain ⟨args, rest, x, _, eq, unit⟩ := (typedFrame s dummy null tx allowed (by
      intro b hb; simp [operands] at hb; subst b; exact bounded _ (.head _)) child).bInv
    exact .w [arg] tail saved v .resultFirst ((List.cons.inj eq).1 ▸ unit)
  | @j_wrap x mx tx _ =>
    cases xs with
    | nil => simp [exec, compileConcrete, compileWithKeyHash, evaluate] at ok
    | cons a rest =>
      have dec := decodeScriptNum_scriptNat_of_le_maxScriptElementSize (bounded a (.head _)) s.flags.script.minimalData
      have splitBody := splitConditional_balanced_ifThen (suffix := []) (compileConcrete_balancedControlFlow x)
      simp only [List.append_nil] at splitBody
      have min (b : StackElement) : minimalIfSatisfied s.flags.script s.context.sigVersion b := trivial
      change exec s (.op .OP_SIZE :: .op .OP_0NOTEQUAL :: .op .OP_IF :: (compileConcrete x ++ [.op .OP_ENDIF])) (a :: rest) alt = _ at ok
      by_cases empty : a.size = 0
      · obtain rfl := ByteArray.size_eq_zero_iff.mp empty
        rw [empty] at dec
        simp [exec, evaluate, dec, min] at ok
        split at ok <;> simp_all [ConditionalFrame.select, selectConditionalBranches, evaluate]
        exact ok.1 ▸ Effect.b [ByteArray.empty] rest _ (fun _ => ⟨false,rfl⟩)
      · have nz : ((a.size : Int) != 0) = true := bne_iff_ne.mpr (by omega)
        have inner : exec s (compileConcrete x) (a :: rest) alt = .success out bs := by
          simp [exec, evaluate, dec, nz, min] at ok
          split at ok <;> simp_all [exec, ConditionalFrame.select, selectConditionalBranches]
        obtain ⟨args, tail, v, eq, rfl, unit⟩ := (typedFrame s dummy null tx allowed bounded inner).bInv
        rw [eq]
        exact .b args tail v unit
  | n_wrap tx =>
    obtain ⟨args, rest, v, rfl, _, _, last⟩ := guardPrefix s _ _ (typedFrame s dummy null tx allowed) _ bounded ok
    simp only [exec, evaluate] at last
    split at last <;> try contradiction
    rw [← (ExecResult.success.inj last).1]
    exact .b args rest _ (fun _ => ⟨_,rfl⟩)
  | @thresh k f fs mx types tx _ unit ts shape _ _ =>
    simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
    have ev : exec s (compileConcrete f ++ (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL]))
        xs alt = .success out bs := by
      simpa [compileConcrete, compileWithKeyHash, compileThreshWithKeyHash, List.append_assoc] using ok
    obtain ⟨args, input, x, rfl, u, small, tail⟩ := guardPrefix s f _ (typedFrame s dummy null tx
      (permittedMember allowed.2 _ (.head _))) _ bounded ev
    obtain ⟨bit, rfl⟩ := u unit
    rw [show boolToElement bit = scriptNat bit.toNat by cases bit <;> rfl] at tail
    obtain ⟨rest, bits, blocks, b, trace, rfl, _, _⟩ := typedTail fs allowed.1.2 (fun child member => by
      obtain ⟨m, ct, _, u⟩ := TapscriptWitness.threshold_rest_member_type ts shape child member
      exact ⟨m, typedFrame s dummy null ct (permittedMember allowed.2 _ (.tail _ member)), u⟩)
      (by cases bit <;> decide : bit.toNat ≤ maxArithmeticScriptNatExclusive) small tail
    rw [trace.input, ← List.append_assoc]
    exact .b _ rest _ (fun _ => ⟨b,rfl⟩)
termination_by sizeOf f
decreasing_by
  all_goals subst_vars
  all_goals try have smaller := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  all_goals simp_wf
  all_goals omega

/-- Split a competing B execution at the untouched suffix, retaining its
actual top element for arithmetic opcodes and conditional tests. -/
theorem evaluate_b_frame {t root f m} {s : Spend t root}
    (typed : HasType .p2wsh f ⟨.B, m⟩) (allowed : fragmentAllowed f = true)
    (dummy : s.flags.script.nullDummy = true) (null : s.flags.script.nullFail = true)
    {xs alt out bs} (bounded : Bounded xs) (ok : exec s (compileConcrete f) xs alt = .success out bs) :
    ∃ w : Witness, ∃ rest value, xs = w.toInitialStack ++ rest ∧ out = value :: rest ∧ bs = alt := by
  obtain ⟨args, rest, v, rfl, rfl, _⟩ := (typedFrame s dummy null typed allowed bounded ok).bInv
  exact ⟨args.reverse, rest, v, by simp [Witness.toInitialStack], rfl,
    evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack ok⟩

/-- A competing W execution protects the parent's operand while consuming
its own argument block. The wrapper fixes the order of the two outputs. -/
theorem evaluate_w_frame {t root f m} {s : Spend t root}
    (typed : HasType .p2wsh f ⟨.W, m⟩) (allowed : fragmentAllowed f = true)
    (dummy : s.flags.script.nullDummy = true) (null : s.flags.script.nullFail = true)
    {saved xs alt out bs} (bounded : Bounded xs) (ok : exec s (compileConcrete f) (saved :: xs) alt = .success out bs) :
    ∃ w : Witness, ∃ rest value, ∃ order : BaseWOutputOrder,
      xs = w.toInitialStack ++ rest ∧ out = order.outputs saved value ++ rest ∧ bs = alt := by
  obtain ⟨args, rest, _, value, order, eq, rfl, _⟩ :=
    (typedFrame s dummy null typed allowed (xs := saved :: xs) bounded ok).wInv
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact ⟨args.reverse, rest, value, order, by simp [Witness.toInitialStack], rfl,
    evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack ok⟩

/-- A successful and_v consumes the V guard's arguments before entering the
second child with the remaining stack and the original alternate stack. -/
theorem evaluate_andV_children {t root x y m} {s : Spend t root}
    (typed : HasType .p2wsh x ⟨.V, m⟩) (allowed : fragmentAllowed x = true)
    (dummy : s.flags.script.nullDummy = true) (null : s.flags.script.nullFail = true)
    {xs alt out bs} (bounded : Bounded xs)
    (ok : exec s (compileConcrete (.and_v x y)) xs alt = .success out bs) :
    ∃ args rest, xs = args ++ rest ∧ exec s (compileConcrete x) xs alt = .success rest alt ∧
      exec s (compileConcrete y) rest alt = .success out bs := by
  obtain ⟨mid, aux, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ok
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash x).scopedAltStack first
  cases typedFrame s dummy null typed allowed bounded first with
  | v args _ => exact ⟨args, _, rfl, first, second⟩

/-- The Bdu condition of andor returns a Boolean and consumes exactly its
own argument prefix. Only the selected arm executes on the remaining stack. -/
theorem evaluate_andor_children {t root x y z m} {s : Spend t root}
    (typed : HasType .p2wsh x ⟨.B, m⟩) (unit : m.u = true) (allowed : fragmentAllowed x = true)
    (dummy : s.flags.script.nullDummy = true) (null : s.flags.script.nullFail = true)
    {xs alt out bs} (bounded : Bounded xs)
    (ok : exec s (compileConcrete (.andor x y z)) xs alt = .success out bs) :
    ∃ args rest bit, xs = args ++ rest ∧
      exec s (compileConcrete x) xs alt = .success (boolToElement bit :: rest) alt ∧
      exec s (compileConcrete (if bit then y else z)) rest alt = .success out bs := by
  have ev : exec s (compileConcrete x ++ ([.op .OP_NOTIF] ++ compileConcrete z ++ [.op .OP_ELSE] ++
      compileConcrete y ++ [.op .OP_ENDIF])) xs alt = .success out bs := by
    simpa [compileConcrete, compileWithKeyHash, List.append_assoc] using ok
  obtain ⟨mid, aux, first, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ev
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash x).scopedAltStack first
  obtain ⟨args, rest, v, rfl, rfl, u⟩ := (typedFrame s dummy null typed allowed bounded first).bInv
  obtain ⟨bit, rfl⟩ := u unit
  have route := evaluate_conditional (s.oracles .base s.compiled.bytes) s.flags.script s.context (e := .op .OP_NOTIF) rfl
    (compileConcrete z) (some (compileConcrete y)) (compileConcrete_balancedControlFlow z)
    (by simpa using compileConcrete_balancedControlFlow y) [] (boolToElement bit :: rest) aux
  simp only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] at route last
  rw [route] at last
  have min : minimalIfSatisfied s.flags.script s.context.sigVersion (boolToElement bit) := trivial
  exact ⟨args, rest, bit, rfl, first, by cases bit <;> simpa [min, ScriptElement.branchChoice] using last⟩

/-- In every successful execution of an admitted threshold, each child
consumes its own argument block and produces a Boolean. The terminal result
is true exactly when the number of true child results equals k. -/
theorem typed_threshold_execution {t root k f fs ty} (s : Spend t root)
    (typed : HasType .p2wsh (.thresh k (f :: fs)) ty) (allowed : fragmentAllowed (.thresh k (f :: fs)) = true)
    (dummy : s.flags.script.nullDummy = true) (null : s.flags.script.nullFail = true)
    {xs alt out bs} (bounded : ∀ x ∈ xs, x.size ≤ maxScriptElementSize)
    (ok : evaluate (s.oracles .base s.compiled.bytes) (compileConcrete (.thresh k (f :: fs))) xs alt
      s.flags.script s.context = .success out bs) :
    ∃ first : Witness, ∃ tail bit bits blocks rest result,
      xs = first.toInitialStack ++ tail ∧
      evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context =
        .success (boolToElement bit :: tail) alt ∧
      ThresholdTailExecution s alt fs bit.toNat tail rest bits blocks ∧
      out = boolToElement result :: rest ∧ bs = alt ∧ (result = true ↔ (bit :: bits).count true = k) := by
  cases typed with
  | thresh tx _ unit ts shape _ _ =>
    simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
    have ev : exec s (compileConcrete f ++ (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL]))
        xs alt = .success out bs := by
      simpa [compileConcrete, compileWithKeyHash, compileThreshWithKeyHash, List.append_assoc] using ok
    obtain ⟨mid, aux, head, tail⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ev
    obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack head
    obtain ⟨args, input, x, rfl, rfl, u⟩ := (typedFrame s dummy null tx
      (permittedMember allowed.2 _ (.head _)) bounded head).bInv
    obtain ⟨bit, rfl⟩ := u unit
    rw [show boolToElement bit = scriptNat bit.toNat by cases bit <;> rfl] at tail
    obtain ⟨rest, bits, blocks, result, trace, outEq, altEq, count⟩ := typedTail fs allowed.1.2 (fun child member => by
      obtain ⟨_, ct, _, u⟩ := TapscriptWitness.threshold_rest_member_type ts shape child member
      exact ⟨_, typedFrame s dummy null ct (permittedMember allowed.2 _ (.tail _ member)), u⟩)
      (by cases bit <;> decide : bit.toNat ≤ maxArithmeticScriptNatExclusive) (suffixBound bounded) tail
    exact ⟨args.reverse, input, bit, bits, blocks, rest, result, by simp [Witness.toInitialStack], head, trace,
      outEq, altEq, by cases bit <;> simpa [List.count_cons, Nat.add_comm] using count⟩

/-- A standard accepted P2SH competitor supplies the complete threshold
trace. CLEANSTACK removes the residual suffix and the true count equals k. -/
theorem p2sh_threshold_competing_execution {k f fs} (s : Spend .p2sh (.thresh k (f :: fs))) (run : Run s)
    (key : CoreKeyPathChecker) {other} (fr : s.Framed other) (policy : StandardCanonical s other)
    (accepted : s.verdict key other = .ok ()) :
    ∃ first : Witness, ∃ tail bit bits blocks,
      other.toInitialStack = ((first :: blocks).map Witness.toInitialStack).flatten ∧
      evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) other.toInitialStack [] s.flags.script s.context =
        .success (boolToElement bit :: tail) [] ∧
      ThresholdTailExecution s [] fs bit.toNat tail [] bits blocks ∧ (bit :: bits).count true = k := by
  obtain ⟨top, aux, ev, truth⟩ := p2sh_competing_evaluate s key fr (run.p2sh rfl) policy run.locktime.1 run.locktime.2 accepted
  have bounded (x) (hx : x ∈ other.reverse) := (fr.1.items x
    (List.mem_append_left [s.compiled.bytes] (List.mem_reverse.mp hx))).1
  obtain ⟨w, tail, bit, bits, blocks, rest, b, input, head, trace, shape, _, count⟩ :=
    typed_threshold_execution s s.compiled.typed s.compiled.allowed policy.nullDummy policy.nullFail bounded ev
  obtain ⟨topEq, rfl⟩ := List.cons.inj shape
  have actual : b = true := by rw [topEq] at truth; cases b <;> exact truth
  refine ⟨w, tail, bit, bits, blocks, ?_, head, trace, count.mp actual⟩
  change other.reverse = _
  rw [input, trace.input]
  simp

end LeanMiniscript.Miniscript.Legacy
