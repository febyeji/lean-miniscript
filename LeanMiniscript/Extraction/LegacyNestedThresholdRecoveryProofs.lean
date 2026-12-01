import LeanMiniscript.Extraction.LegacyTypedCompetingProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness CandidatePair

private abbrev evalAt {t root} (s : Spend t root) (f : CoreFragment) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context

/- A false threshold can still have true children. Equality with the
count-zero dissatisfaction follows once the parent excludes signatures
for that threshold. The true clause supplies the parent's inclusion proof. -/
private structure RowAgreement {t root} (s : Spend t root) (other : Witness)
    (f : CoreFragment) (bit : Bool) (w : Witness) : Prop where
  hit : bit = true → CheckedSlot s other f
  agrees : ∀ {expected}, generatedRow s.env f bit = some expected →
    (bit = false → ¬CheckedSlot s other f) → w = expected

private def ClassifiesB {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃w : Witness⦄ ⦃rest alt bit⦄, (∀ b ∈ w.toInitialStack ++ rest, b ∈ other) →
    evalAt s f (w.toInitialStack ++ rest) alt = .success (boolToElement bit :: rest) alt →
    RowAgreement s other f bit w

private def ClassifiesW {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃w : Witness⦄ ⦃rest alt saved bit⦄ (order : BaseWOutputOrder), (∀ b ∈ w.toInitialStack ++ rest, b ∈ other) →
    evalAt s f (saved :: (w.toInitialStack ++ rest)) alt = .success (order.outputs saved (boolToElement bit) ++ rest) alt →
    RowAgreement s other f bit w

private theorem sameBool {a b : Bool} (eq : boolToElement a = boolToElement b) : a = b := by
  have same := congrArg castToBool eq
  simpa using same

private theorem ClassifiesB.of_observes {t root f other} {s : Spend t root}
    (obs : ObservesB s other f) (signed : (satisfactionCandidates f s.env).unsignedSat = false) :
    ClassifiesB s other f := by
  intro w rest alt bit seen ok
  obtain ⟨b, v, tail, eq, shape, _, row⟩ := obs seen ok
  obtain ⟨bits, rfl⟩ := List.cons.inj shape
  obtain rfl := sameBool bits
  have same := congrArg List.reverse (List.append_cancel_right eq)
  obtain rfl : w = v := by simpa [Witness.toInitialStack] using same
  exact ⟨fun h => row.checked h signed, fun gen _ => Option.some.inj (row.generated.symm.trans gen)⟩

private theorem ClassifiesB.alt {t root other x} {s : Spend t root} (child : ClassifiesB s other x) :
    ClassifiesW s other (.a x) := by
  intro w rest alt saved bit order seen ok
  obtain ⟨_, _, result, input, output, _, inner⟩ := evaluate_alt_child ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj input
  have eq : result = boolToElement bit :: rest := by
    cases order <;> simp_all [BaseWOutputOrder.outputs]
  rw [eq] at inner
  have row := child seen inner
  exact ⟨row.hit, row.agrees⟩

private theorem ClassifiesB.swap {t root other x ty} {s : Spend t root} (child : ClassifiesB s other x)
    (typed : HasType .p2wsh (.s x) ty) (allowed : fragmentAllowed x = true) : ClassifiesW s other (.s x) := by
  intro w rest alt saved bit order seen ok
  obtain ⟨_, arg, tail, v, input, output, _, inner⟩ := evaluate_swap_child typed allowed ok
  obtain ⟨rfl, input⟩ := List.cons.inj input
  have eq : v = boolToElement bit ∧ tail = rest := by cases order <;> simp_all [BaseWOutputOrder.outputs]
  obtain ⟨rfl, rfl⟩ := eq
  have stackEq : w.toInitialStack = [arg] := List.append_cancel_right (List.cons.inj input).2
  have wire : w = [arg] := by simpa [Witness.toInitialStack] using congrArg List.reverse stackEq
  subst w
  have row := child (w := [arg]) (rest := []) (by simpa [Witness.toInitialStack] using seen arg (.head _)) inner
  exact ⟨row.hit, row.agrees⟩

private inductive Rows {t root} (s : Spend t root) (other : Witness) :
    List CoreFragment → List Bool → List Witness → Prop where
  | nil : Rows s other [] [] []
  | cons {f fs b bits w ws} : RowAgreement s other f b w → Rows s other fs bits ws →
      Rows s other (f :: fs) (b :: bits) (w :: ws)

private theorem Rows.lengths {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks) :
    bits.length = fs.length := by induction rows <;> simp_all

private theorem Rows.hitAt {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks)
    (i : Nat) {child} (src : fs[i]? = some child) (bit : bits[i]? = some true) : CheckedSlot s other child := by
  induction rows generalizing i with
  | nil => simp at src
  | cons r _ ih => cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at src bit; exact src ▸ r.hit bit
    | succ i => exact ih i src bit

private theorem Rows.agree {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks)
    {expected} (choices : ChoiceFrames (satisfactionCandidatesList fs s.env) bits expected)
    (exclude : ∀ (i : Nat) child, fs[i]? = some child → bits[i]? = some false → ¬CheckedSlot s other child) :
    blocks = expected := by
  have projections := choiceFrames_projections choices
  clear choices
  induction rows generalizing expected with
  | nil => simpa using projections
  | @cons f fs b bits w ws row rows ih =>
    cases expected with
    | nil => contradiction
    | cons head expected =>
      obtain ⟨h, tail⟩ := List.cons.inj projections
      have gen : generatedRow s.env f b = some head := by cases b <;> exact h
      rw [row.agrees gen (fun eq => exclude 0 f rfl (by simp [eq])), ih
        (fun i child a b => exclude (i+1) child a b) tail]

private theorem ThresholdTailExecution.rows {t root fs n xs rest bits blocks alt other} {s : Spend t root}
    (trace : ThresholdTailExecution s alt fs n xs rest bits blocks) (children : ∀ c ∈ fs, ClassifiesW s other c)
    (seen : ∀ b ∈ xs, b ∈ other) : Rows s other fs bits blocks := by
  induction trace with
  | nil => exact .nil
  | cons order step _ ih =>
    exact .cons (children _ (.head _) order seen step)
      (ih (fun c h => children c (.tail _ h)) (fun b h => seen b (List.mem_append_right _ h)))

private theorem slotAt {t root k fs args other i f} {s : Spend t root} (run : Run s)
    (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other) (strict : s.flags.script.strictEncoding = true)
    (path : FragmentPath (.thresh k fs) root) (src : fs[i]? = some f) (hit : CheckedSlot s other f)
    {positions} (chosen : thresholdPositions k (satisfactionCandidatesList fs s.env) = some positions) : i ∈ positions := by
  obtain ⟨sig, seen, key, hk, check⟩ := hit
  have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes s.context.sigHash).mp
    (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true check)
  obtain ⟨_, _, same, mem, _⟩ := checked_threshold_position run gen reuse strict path src hk seen
    (P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok check) valid
  exact Option.some.inj (same.symm.trans chosen) ▸ mem

private theorem liftHit {t root other k fs child} {s : Spend t root}
    (member : child ∈ fs) (hit : CheckedSlot s other child) : CheckedSlot s other (.thresh k fs) := by
  obtain ⟨sig, seen, key, hk, check⟩ := hit
  exact ⟨sig, seen, key, threshold_keys_member member key hk, check⟩

private theorem classifyRows {t root k fs other args bits blocks} {s : Spend t root} (run : Run s)
    (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other) (strict : s.flags.script.strictEncoding = true)
    (path : FragmentPath (.thresh k fs) root) (valid : candidateThresholdValid k fs.length)
    (rows : Rows s other fs bits blocks) {result w} (count : result = true ↔ bits.count true = k)
    (wire : w.toInitialStack = (blocks.map Witness.toInitialStack).flatten) :
    RowAgreement s other (.thresh k fs) result w := by
  constructor
  · intro truth
    have mem : true ∈ bits := List.count_pos_iff.mp (by rw [count.mp truth]; exact Nat.pos_of_ne_zero valid.1)
    obtain ⟨i, bound, bit⟩ := List.getElem_of_mem mem
    have inside : i < fs.length := rows.lengths ▸ bound
    exact liftHit (List.getElem_mem inside) (rows.hitAt i (List.getElem?_eq_getElem inside)
      (by simp [List.getElem?_eq_getElem bound, bit]))
  · intro expected selected exclude
    suffices layout : ∃ frames, ChoiceFrames (satisfactionCandidatesList fs s.env) bits frames ∧
        expected.toInitialStack = (frames.map Witness.toInitialStack).flatten ∧
        ∀ (i : Nat) f, fs[i]? = some f → bits[i]? = some false → ¬CheckedSlot s other f by
      obtain ⟨frames, choices, stacked, absent⟩ := layout
      rw [rows.agree choices absent, ← stacked] at wire
      simpa [Witness.toInitialStack] using congrArg List.reverse wire
    cases result with
    | true =>
      change satisfy (.thresh k fs) s.env = some expected at selected
      rw [satisfy_thresh_valid _ _ _ valid, ← satisfactionCandidatesList_eq_map] at selected
      obtain ⟨positions, chosen, assembled⟩ := thresholdSatisfaction_usable_positions selected
      rw [← List.length_reverse (as := satisfactionCandidatesList fs s.env)] at assembled
      obtain ⟨frames, choices, quota, stacked⟩ := assembleThreshold_layout assembled
      simp only [List.reverse_reverse, List.length_reverse, satisfactionCandidatesList_eq_map, List.length_map] at choices quota stacked
      have flagsEq : bits = positionFlags positions fs.length := by
        apply (count_le_and_eq_of_inclusion (by simp [positionFlags, rows.lengths]) ?_).2 ((count.mp rfl).trans quota.symm)
        intro i bit
        have inside : i < fs.length := rows.lengths ▸ (List.getElem?_eq_some_iff.mp bit).1
        have src := List.getElem?_eq_getElem (l := fs) inside
        have incl := slotAt run gen reuse strict path src (rows.hitAt i src bit) chosen
        simp [positionFlags, List.getElem?_range inside, incl]
      refine ⟨frames, by simpa [flagsEq, satisfactionCandidatesList_eq_map] using choices, stacked, ?_⟩
      intro i f src bit hit
      have incl := slotAt run gen reuse strict path src hit chosen
      rw [flagsEq] at bit
      simp [positionFlags, List.getElem?_range (List.getElem?_eq_some_iff.mp src).1, incl] at bit
    | false =>
      change dissatisfy (.thresh k fs) s.env = some expected at selected
      rw [dissatisfy_thresh_valid _ _ _ valid, ← satisfactionCandidatesList_eq_map] at selected
      obtain ⟨frames, trace⟩ := thresholdDissatisfaction_choiceTrace selected
      obtain ⟨flags, choices, zero⟩ := trace.toChoiceFrames
      have no (i : Nat) {f} (src : fs[i]? = some f) : ¬CheckedSlot s other f :=
        fun hit => exclude rfl (liftHit (List.mem_of_getElem? src) hit)
      have eq : bits = flags := by
        have arity : bits.length = flags.length := by simpa [satisfactionCandidatesList_eq_map, rows.lengths] using choices.lengths.1.symm
        apply List.ext_getElem arity
        intro i bi fi
        have src := List.getElem?_eq_getElem (l := fs) (rows.lengths ▸ bi)
        have off : bits[i] = false := by
          cases b : bits[i]
          · rfl
          · exact (no i src (rows.hitAt i src (by simp [List.getElem?_eq_getElem bi, b]))).elim
        have allFalse := choices.allFalse_of_sum_eq_zero zero
        have flag := congrArg (fun bs : List Bool => bs[i]?) allFalse
        rw [off]
        rw [List.getElem?_eq_getElem fi, List.getElem?_replicate_of_lt fi] at flag
        exact (Option.some.inj flag).symm
      exact ⟨frames, eq ▸ choices, trace.toInitialStack, fun i f src _ => no i src⟩

private theorem ClassifiesB.threshold {t root args other k f fs ty} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath (.thresh k (f :: fs)) root) (typed : HasType .p2wsh (.thresh k (f :: fs)) ty)
    (allowed : fragmentAllowed (.thresh k (f :: fs)) = true) (head : ClassifiesB s other f)
    (children : ∀ c ∈ fs, ClassifiesW s other c) : ClassifiesB s other (.thresh k (f :: fs)) := by
  intro w rest alt b seen ok
  obtain ⟨first, tail, bit, bits, blocks, _, result, input, step, trace, output, _, count⟩ :=
    typed_threshold_execution s typed allowed policy.nullDummy policy.nullFail (fun x h => mat.bound x (seen x h)) ok
  obtain ⟨eq, rfl⟩ := List.cons.inj output
  obtain rfl := sameBool eq
  rw [input] at seen step
  have firstRow := head seen step
  have tailRows := trace.rows children (fun x h => seen x (List.mem_append_right _ h))
  have wire : w.toInitialStack = ((first :: blocks).map Witness.toInitialStack).flatten := by
    rw [trace.input, ← List.append_assoc] at input
    exact List.append_cancel_right input
  simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
  have valid : candidateThresholdValid k (f :: fs).length :=
    ⟨by have pos := allowed.1.1.1; omega, allowed.1.1.2, ArithmeticScriptNatSafe.of_lt allowed.1.2⟩
  exact classifyRows run gen reuse policy.strictEnc path valid (.cons firstRow tailRows) count wire

/-- Signature leaves and thresholds of arbitrary depth. W children may
use either legacy wrapper wherever the correctness type permits it. -/
inductive SignatureThresholdTree : CoreFragment → Prop where
  | leaf {f} : SignatureLeaf f → SignatureThresholdTree f
  | alt {x} : SignatureThresholdTree x → SignatureThresholdTree (.a x)
  | swap {x} : SignatureThresholdTree x → SignatureThresholdTree (.s x)
  | threshold {k f fs} : SignatureThresholdTree f →
      (∀ c ∈ fs, SignatureThresholdTree c) →
      SignatureThresholdTree (.thresh k (f :: fs))

private theorem SignatureLeaf.signed {f ty} (leaf : SignatureLeaf f) (env : SatEnv)
    (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true) :
    (satisfactionCandidates f env).unsignedSat = false := by
  have mal : ∃ m, HasMalleability .p2wsh f m ∧ m.s = true := by
    cases leaf with
    | pk k => exact ⟨_, .c (.pk_k k), rfl⟩
    | pkh k => exact ⟨_, .c (.pk_h k), rfl⟩
    | multi k keys => exact ⟨_, .multi k keys trivial, rfl⟩
  obtain ⟨m, mal, signed⟩ := mal
  have hasSig := (candidateModifiers_of_arity env (candidateArity f allowed) typed mal).signedSat signed
  cases row : (satisfactionCandidates f env).sat with
  | impossible => simp [unsignedSat, row]
  | candidate c => simp [unsignedSat, row, hasSig c row]

private theorem SignatureThresholdTree.classifies {t root f ty args other} {s : Spend t root}
    (tree : SignatureThresholdTree f) (run : Run s) (gen : satisfyFinal root s.env = some args)
    (reuse : Reuse s args other) (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true) :
    (if ty.base = .W then ClassifiesW s other f else ClassifiesB s other f) := by
  induction tree generalizing ty with
  | leaf leaf =>
    have recover := ClassifiesB.of_observes (leaf.observes run gen reuse policy mat path allowed) (leaf.signed _ typed allowed)
    cases leaf <;> cases typed <;> exact recover
  | alt _ ih =>
    cases typed with
    | a_wrap tx => exact ClassifiesB.alt (ih ((FragmentPath.wrapper .a .here).trans path) tx allowed)
  | swap _ ih =>
    have sw := typed
    cases typed with
    | s_wrap tx _ => exact ClassifiesB.swap (ih ((FragmentPath.wrapper .s .here).trans path) tx allowed) sw allowed
  | @threshold k f fs first children ih restIH =>
    have ht := typed
    cases typed with
    | thresh tx _ _ ts shape _ _ =>
      have listOk := (Bool.and_eq_true_iff.mp allowed).2
      apply ClassifiesB.threshold run gen reuse policy mat path ht allowed
        (ih ((FragmentPath.of_threshold_member k (.head _) .here).trans path) tx (permittedMember listOk _ (.head _)))
      intro c h
      obtain ⟨_, ct, _, _⟩ := TapscriptWitness.threshold_rest_member_type ts shape c h
      exact restIH c h ((FragmentPath.of_threshold_member k (List.mem_cons_of_mem f h) .here).trans path)
        ct (permittedMember listOk c (List.mem_cons_of_mem f h))

/-- Standard canonical scriptSig uniqueness for recursively nested thresholds
with PK, PKH and multisig leaves. A false subthreshold may have consumed a
valid signature. A selected false position excludes that case by key disclosure. -/
theorem nested_threshold_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : SignatureThresholdTree f) : Claim s key .standardCanonicalNonMalleability := by
  intro args other _ framed _ policy gen reuse accepted
  obtain ⟨top, bs, ok, truth⟩ := p2sh_competing_evaluate s key framed (run.p2sh rfl) policy run.locktime.1 run.locktime.2 accepted
  have mat := CompetingMaterial.of_reuse run gen reuse policy.strictEnc framed
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack ok
  suffices unit : top = trueElement by
    subst top
    have recover := tree.classifies run gen reuse policy mat .here s.compiled.typed s.compiled.allowed
    rw [if_neg (by rw [s.compiled.topLevel]; decide)] at recover
    have row := recover (w := other) (rest := []) (alt := []) (bit := true)
      (by simp [Witness.toInitialStack]) (by simpa [evalAt, Witness.toInitialStack, boolToElement] using ok)
    exact congrArg s.scriptSig (row.agrees (satisfyFinal_some_satisfy gen) (by simp))
  cases tree with
  | alt | swap =>
    have typed := s.compiled.typed
    have base := s.compiled.topLevel
    generalize s.compiled.ty = ty at typed base
    cases typed
    contradiction
  | leaf leaf =>
    obtain ⟨b, _, _, _, shape, _⟩ := leaf.observes run gen reuse policy mat .here s.compiled.allowed
      (fun _ h => List.mem_reverse.mp h) ok
    rw [(List.cons.inj shape).1] at truth ⊢
    cases b <;> first | rfl | contradiction
  | threshold =>
    obtain ⟨_, _, _, _, _, _, b, _, _, _, shape, _⟩ := typed_threshold_execution s s.compiled.typed s.compiled.allowed
      policy.nullDummy policy.nullFail (fun x h => mat.bound x (List.mem_reverse.mp h)) ok
    rw [(List.cons.inj shape).1] at truth ⊢
    cases b <;> first | rfl | contradiction

end LeanMiniscript.Miniscript.Legacy
