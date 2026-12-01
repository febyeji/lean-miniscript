import LeanMiniscript.Extraction.LegacyUnsignedGuardRecoveryProofs
import LeanMiniscript.Extraction.TapscriptRecovery.ThresholdExecution

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness CandidatePair

private abbrev evalAt {t root} (s : Spend t root) (f : CoreFragment) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context

abbrev Expressive (f : CoreFragment) :=
  ∃ m, HasMalleability .p2wsh f m ∧ m.e = true

/-- A signed true row discloses a checked slot. A false row must agree
with the generator's dissatisfaction when it is expressive and the parent
excludes signatures for that child. -/
structure RowAgreement {t root} (s : Spend t root) (other : Witness)
    (f : CoreFragment) (bit : Bool) (w : Witness) : Prop where
  hit : bit = true → (satisfactionCandidates f s.env).unsignedSat = false → CheckedSlot s other f
  agrees : ∀ {expected}, generatedRow s.env f bit = some expected →
    (bit = false → Expressive f ∧ ¬CheckedSlot s other f) → w = expected

/-- Classify the argument block recovered from a unit B execution. -/
def ClassifiesB {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃w : Witness⦄ ⦃rest alt bit⦄, (∀ b ∈ w.toInitialStack ++ rest, b ∈ other) →
    evalAt s f (w.toInitialStack ++ rest) alt = .success (boolToElement bit :: rest) alt →
    RowAgreement s other f bit w

/-- The W form allows either position of the protected parent operand. -/
def ClassifiesW {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃w : Witness⦄ ⦃rest alt saved bit⦄ (order : BaseWOutputOrder), (∀ b ∈ w.toInitialStack ++ rest, b ∈ other) →
    evalAt s f (saved :: (w.toInitialStack ++ rest)) alt = .success (order.outputs saved (boolToElement bit) ++ rest) alt →
    RowAgreement s other f bit w

private theorem sameBool {a b : Bool} (eq : boolToElement a = boolToElement b) : a = b := by
  have same := congrArg castToBool eq
  simpa using same

theorem ClassifiesB.of_observes {t root f other} {s : Spend t root}
    (obs : ObservesB s other f) :
    ClassifiesB s other f := by
  intro w rest alt bit seen ok
  obtain ⟨b, v, tail, eq, shape, _, row⟩ := obs seen ok
  obtain ⟨bits, rfl⟩ := List.cons.inj shape
  obtain rfl := sameBool bits
  have same := congrArg List.reverse (List.append_cancel_right eq)
  obtain rfl : w = v := by simpa [Witness.toInitialStack] using same
  exact ⟨row.checked, fun gen _ => Option.some.inj (row.generated.symm.trans gen)⟩

theorem ClassifiesB.alt {t root other x} {s : Spend t root} (child : ClassifiesB s other x) :
    ClassifiesW s other (.a x) := by
  intro w rest alt saved bit order seen ok
  obtain ⟨_, _, result, input, output, _, inner⟩ := evaluate_alt_child ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj input
  have eq : result = boolToElement bit :: rest := by
    cases order <;> simp_all [BaseWOutputOrder.outputs]
  rw [eq] at inner
  have row := child seen inner
  refine ⟨row.hit, fun gen free => row.agrees gen fun off => ?_⟩
  obtain ⟨⟨_, hm, e⟩, absent⟩ := free off
  cases hm with | a hx => exact ⟨⟨_, hx, e⟩, absent⟩

theorem ClassifiesB.swap {t root other x ty} {s : Spend t root} (child : ClassifiesB s other x)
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
  refine ⟨row.hit, fun gen free => row.agrees gen fun off => ?_⟩
  obtain ⟨⟨_, hm, e⟩, absent⟩ := free off
  cases hm with | s hx => exact ⟨⟨_, hx, e⟩, absent⟩

private inductive Rows {t root} (s : Spend t root) (other : Witness) :
    List CoreFragment → List Bool → List Witness → Prop where
  | nil : Rows s other [] [] []
  | cons {f fs b bits w ws} : RowAgreement s other f b w → Rows s other fs bits ws →
      Rows s other (f :: fs) (b :: bits) (w :: ws)

private theorem Rows.lengths {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks) :
    bits.length = fs.length := by induction rows <;> simp_all

private theorem Rows.hitAt {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks)
    (i : Nat) {child} (src : fs[i]? = some child) (bit : bits[i]? = some true)
    (signed : (satisfactionCandidates child s.env).unsignedSat = false) : CheckedSlot s other child := by
  induction rows generalizing i with
  | nil => simp at src
  | cons r _ ih => cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at src bit; subst child; exact r.hit bit signed
    | succ i => exact ih i src bit

private theorem Rows.agree {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks)
    (expressive : ∀ f ∈ fs, Expressive f) {expected} (choices : ChoiceFrames (satisfactionCandidatesList fs s.env) bits expected)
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
      rw [row.agrees gen (fun eq => ⟨expressive f (.head _), exclude 0 f rfl (by simp [eq])⟩), ih
        (fun c h => expressive c (.tail _ h)) (fun i child a b => exclude (i+1) child a b) tail]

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

private theorem childModifier {fs mods} (mal : HasMalleabilityList .p2wsh fs mods)
    (p : MalleabilityModifiers → Prop) (all : ∀ m ∈ mods, p m) {f} (mem : f ∈ fs) :
    ∃ m, HasMalleability .p2wsh f m ∧ p m := by
  cases mal with
  | nil => contradiction
  | cons h tail =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, h, all _ (.head _)⟩
    · exact childModifier tail p (fun m hm => all m (.tail _ hm)) mem
termination_by fs.length

private theorem signedChildren {fs mods} (mal : HasMalleabilityList .p2wsh fs mods)
    (all : MalleabilityModifiers.allS mods = true) {f} (mem : f ∈ fs) :
    ∃ m, HasMalleability .p2wsh f m ∧ m.s = true := by
  apply childModifier mal _ _ mem
  clear mem mal
  induction mods with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp all
    simpa [a] using ih b

theorem threshold_child_modifiers {k fs m} (mal : HasMalleability .p2wsh (.thresh k fs) m)
    (nm : m.nonMalleable = true) {f} (mem : f ∈ fs) :
    ∃ cm, HasMalleability .p2wsh f cm ∧ cm.nonMalleable = true ∧ cm.e = true := by
  obtain ⟨mods, children, n, e, bound⟩ := TapscriptRecovery.ThresholdRun.threshold_malleability_children mal nm
  apply childModifier children _ _ mem
  clear mem children bound
  induction mods with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨nm, tailNm⟩ := Bool.and_eq_true_iff.mp n
    obtain ⟨ex, tailE⟩ := Bool.and_eq_true_iff.mp e
    simpa [nm, ex] using ih tailNm tailE

private theorem unsigned_of_flag {pair : CandidatePair} (flag : pair.unsignedSat = true) :
    TapscriptRecovery.OrI.RawUnsigned pair.sat := by
  cases eq : pair.sat with
  | impossible => simp [unsignedSat, eq] at flag
  | candidate c => exact ⟨c, rfl, by simpa [unsignedSat, eq] using flag⟩

private theorem Rows.unsigned {t root fs bits blocks other} {s : Spend t root} (rows : Rows s other fs bits blocks)
    (dsat : ∀ f ∈ fs, TapscriptRecovery.OrI.RawUnsigned (satisfactionCandidates f s.env).dsat)
    (absent : ∀ f ∈ fs, ¬CheckedSlot s other f) :
    TapscriptRecovery.ThresholdRun.UnsignedRows (satisfactionCandidatesList fs s.env) (bits.count true) := by
  suffices extend : ∀ {prior n}, TapscriptRecovery.ThresholdRun.UnsignedRows prior n →
      TapscriptRecovery.ThresholdRun.UnsignedRows (prior ++ satisfactionCandidatesList fs s.env) (n + bits.count true) by
    simpa using extend .nil
  induction rows with
  | nil => intro _ _ prev; simpa using prev
  | @cons f fs b bits w ws row _ ih =>
    intro prior n prev
    have extendTail {pairs count} := @ih (fun c h => dsat c (.tail _ h)) (fun c h => absent c (.tail _ h)) pairs count
    cases b with
    | false => simpa [satisfactionCandidatesList, List.append_assoc] using
        extendTail (.dsat prev (dsat f (.head _)))
    | true =>
      have flag : (satisfactionCandidates f s.env).unsignedSat = true := by
        cases h : (satisfactionCandidates f s.env).unsignedSat
        · exact (absent f (.head _) (row.hit rfl h)).elim
        · rfl
      simpa [satisfactionCandidatesList, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        extendTail (.sat prev (unsigned_of_flag flag))

private theorem classifyRows {t root k fs other args bits blocks} {s : Spend t root} (run : Run s)
    (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other) (strict : s.flags.script.strictEncoding = true)
    (path : FragmentPath (.thresh k fs) root) (valid : candidateThresholdValid k fs.length)
    (typedChild : ∀ f ∈ fs, ∃ ty, HasType .p2wsh f ty)
    (allowedChild : ∀ f ∈ fs, fragmentAllowed f = true)
    (static : ∀ f ∈ fs, ∃ cm, HasMalleability .p2wsh f cm ∧ cm.nonMalleable = true ∧ cm.e = true)
    (rows : Rows s other fs bits blocks) {result w} (count : result = true ↔ bits.count true = k)
    (wire : w.toInitialStack = (blocks.map Witness.toInitialStack).flatten) :
    RowAgreement s other (.thresh k fs) result w := by
  constructor
  · intro truth signed
    by_contra absent
    have raw := rows.unsigned (fun f h => by
      obtain ⟨ty, ct⟩ := typedChild f h
      obtain ⟨m, hm, nm, e⟩ := static f h
      obtain ⟨c, eq, unsigned, _⟩ :=
        (candidateModifiers_of_arity s.env (candidateArity f (allowedChild f h)) ct hm).expressiveDsat nm e
      exact ⟨c, eq, unsigned⟩) (fun _ h hit => absent (liftHit h hit))
    rw [count.mp truth] at raw
    obtain ⟨c, eq, flag⟩ := raw.threshold_unsigned
    simp only [unsignedSat, satisfactionCandidates_thresh_sat _ _ _ valid, ← satisfactionCandidatesList_eq_map, eq,
      flag, Bool.not_false] at signed
    contradiction
  · intro expected selected exclude
    suffices layout : ∃ frames, ChoiceFrames (satisfactionCandidatesList fs s.env) bits frames ∧
        expected.toInitialStack = (frames.map Witness.toInitialStack).flatten ∧
        ∀ (i : Nat) f, fs[i]? = some f → bits[i]? = some false → ¬CheckedSlot s other f by
      obtain ⟨frames, choices, stacked, absent⟩ := layout
      have expressive (f) (h : f ∈ fs) : Expressive f := by
        obtain ⟨m, hm, _, e⟩ := static f h
        exact ⟨m, hm, e⟩
      rw [rows.agree expressive choices absent, ← stacked] at wire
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
        have incl : i ∈ positions := by
          cases flag : (satisfactionCandidates fs[i] s.env).unsignedSat with
          | false => exact slotAt run gen reuse strict path src (rows.hitAt i src bit flag) chosen
          | true => exact (thresholdPositions_spec chosen).2 i _ (by simp [satisfactionCandidatesList_eq_map, src]) flag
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
        fun hit => (exclude rfl).2 (liftHit (List.mem_of_getElem? src) hit)
      have eq : bits = flags := by
        have arity : bits.length = flags.length := by simpa [satisfactionCandidatesList_eq_map, rows.lengths] using choices.lengths.1.symm
        apply List.ext_getElem arity
        intro i bi fi
        have inside : i < fs.length := rows.lengths ▸ bi
        have src := List.getElem?_eq_getElem (l := fs) inside
        have off : bits[i] = false := by
          cases b : bits[i]
          · rfl
          · obtain ⟨_, hm, e⟩ := (exclude rfl).1
            cases hm with
            | thresh children =>
              have mem := List.mem_of_getElem? src
              obtain ⟨m, cm, sm⟩ := signedChildren children e mem
              obtain ⟨_, ct⟩ := typedChild _ mem
              have hs := (candidateModifiers_of_arity s.env (candidateArity _ (allowedChild _ mem)) ct cm).signedSat sm
              have flag : (satisfactionCandidates fs[i] s.env).unsignedSat = false := by
                cases eq : (satisfactionCandidates fs[i] s.env).sat with
                | impossible => simp [unsignedSat, eq]
                | candidate c => simp [unsignedSat, eq, hs c eq]
              exact (no i src (rows.hitAt i src (by simp [List.getElem?_eq_getElem bi, b]) flag)).elim
        have allFalse := choices.allFalse_of_sum_eq_zero zero
        have flag := congrArg (fun bs : List Bool => bs[i]?) allFalse
        rw [off]
        rw [List.getElem?_eq_getElem fi, List.getElem?_replicate_of_lt fi] at flag
        exact (Option.some.inj flag).symm
      exact ⟨frames, eq ▸ choices, trace.toInitialStack, fun i f src _ => no i src⟩

theorem ClassifiesB.threshold {t root args other k f fs ty} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath (.thresh k (f :: fs)) root) (typed : HasType .p2wsh (.thresh k (f :: fs)) ty)
    {m} (mal : HasMalleability .p2wsh (.thresh k (f :: fs)) m) (nm : m.nonMalleable = true)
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
  apply classifyRows run gen reuse policy.strictEnc path valid _ (permittedMember allowed.2)
    (fun _ h => threshold_child_modifiers mal nm h) (.cons firstRow tailRows) count wire
  intro child h
  cases typed with
  | thresh tx _ _ ts shape _ _ =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, tx⟩
    · obtain ⟨_, ct, _⟩ := threshold_rest_member_type ts shape _ h
      exact ⟨_, ct⟩

/-- Signature leaves and thresholds of arbitrary depth. W children may
use either legacy wrapper wherever the correctness type permits it. -/
inductive SignatureThresholdTree : CoreFragment → Prop where
  | leaf {f} : SignatureLeaf f → SignatureThresholdTree f
  | alt {x} : SignatureThresholdTree x → SignatureThresholdTree (.a x)
  | swap {x} : SignatureThresholdTree x → SignatureThresholdTree (.s x)
  | threshold {k f fs} : SignatureThresholdTree f →
      (∀ c ∈ fs, SignatureThresholdTree c) →
      SignatureThresholdTree (.thresh k (f :: fs))

/-- Thresholds of arbitrary depth over a family of two-row B children. -/
inductive ThresholdTree (condition : CoreFragment → Prop) : CoreFragment → Prop where
  | leaf {f} : condition f → ThresholdTree condition f
  | alt {x} : ThresholdTree condition x → ThresholdTree condition (.a x)
  | swap {x} : ThresholdTree condition x → ThresholdTree condition (.s x)
  | threshold {k f fs} : ThresholdTree condition f →
      (∀ c ∈ fs, ThresholdTree condition c) →
      ThresholdTree condition (.thresh k (f :: fs))

private theorem ThresholdTree.classifies {t root f ty m args other condition} {s : Spend t root}
    (tree : ThresholdTree condition f) (run : Run s) (gen : satisfyFinal root s.env = some args)
    (reuse : Reuse s args other) (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true)
    (leafBase : ∀ {f ty}, condition f → HasType .p2wsh f ty → ty.base = .B)
    (observe : ObservableConditions s condition) (mal : HasMalleability .p2wsh f m) (nm : m.nonMalleable = true) :
    (if ty.base = .W then ClassifiesW s other f else ClassifiesB s other f) := by
  induction tree generalizing ty m with
  | leaf leaf =>
    rw [leafBase leaf typed]
    exact ClassifiesB.of_observes (observe gen reuse policy mat leaf path allowed)
  | alt _ ih =>
    cases typed with
    | a_wrap tx =>
      cases mal with | a hx => exact ClassifiesB.alt (ih ((FragmentPath.wrapper .a .here).trans path) tx allowed hx nm)
  | swap _ ih =>
    have sw := typed
    cases typed with
    | s_wrap tx _ =>
      cases mal with | s hx => exact ClassifiesB.swap (ih ((FragmentPath.wrapper .s .here).trans path) tx allowed hx nm) sw allowed
  | @threshold k f fs first children ih restIH =>
    have ht := typed
    cases typed with
    | thresh tx _ _ ts shape _ _ =>
      have listOk := (Bool.and_eq_true_iff.mp allowed).2
      obtain ⟨_, hm, hn, _⟩ := threshold_child_modifiers mal nm (.head _)
      apply ClassifiesB.threshold run gen reuse policy mat path ht mal nm allowed
        (ih ((FragmentPath.of_threshold_member k (.head _) .here).trans path) tx (permittedMember listOk _ (.head _)) hm hn)
      intro c h
      obtain ⟨_, ct, _, _⟩ := TapscriptWitness.threshold_rest_member_type ts shape c h
      obtain ⟨_, cm, cn, _⟩ := threshold_child_modifiers mal nm (.tail f h)
      exact restIH c h ((FragmentPath.of_threshold_member k (List.mem_cons_of_mem f h) .here).trans path)
        ct (permittedMember listOk c (List.mem_cons_of_mem f h)) cm cn

/-- Nested thresholds recover their false rows when the threshold is expressive.
Every unsigned true row is a mandatory position in a usable selection. -/
theorem nested_threshold_p2sh_unique_of_observes {f condition} (s : Spend .p2sh f) (run : Run s)
    (key : CoreKeyPathChecker) (tree : ThresholdTree condition f)
    (leafBase : ∀ {f ty}, condition f → HasType .p2wsh f ty → ty.base = .B)
    (observe : ObservableConditions s condition) : Claim s key .standardCanonicalNonMalleability := by
  intro args other _ framed _ policy gen reuse accepted
  obtain ⟨top, bs, ok, truth⟩ := p2sh_competing_evaluate s key framed (run.p2sh rfl) policy run.locktime.1 run.locktime.2 accepted
  have mat := CompetingMaterial.of_reuse run gen reuse policy.strictEnc framed
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack ok
  suffices unit : top = trueElement by
    subst top
    obtain ⟨_, mal, nm, _⟩ := run.malleability
    have recover := tree.classifies run gen reuse policy mat .here s.compiled.typed s.compiled.allowed leafBase observe mal nm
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
    obtain ⟨b, _, _, _, shape, _⟩ := observe gen reuse policy mat leaf .here s.compiled.allowed
      (fun _ h => List.mem_reverse.mp h) ok
    rw [(List.cons.inj shape).1] at truth ⊢
    cases b <;> first | rfl | contradiction
  | threshold =>
    obtain ⟨_, _, _, _, _, _, b, _, _, _, shape, _⟩ := typed_threshold_execution s s.compiled.typed s.compiled.allowed
      policy.nullDummy policy.nullFail (fun x h => mat.bound x (List.mem_reverse.mp h)) ok
    rw [(List.cons.inj shape).1] at truth ⊢
    cases b <;> first | rfl | contradiction

/-- Standard canonical scriptSig uniqueness for recursively nested thresholds
with PK, PKH and multisig leaves. A false subthreshold may have consumed a
valid signature. A selected false position excludes that case by key disclosure. -/
theorem nested_threshold_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : SignatureThresholdTree f) : Claim s key .standardCanonicalNonMalleability := by
  have convert {x} (tree : SignatureThresholdTree x) : ThresholdTree SignatureLeaf x := by
    induction tree with
    | leaf h => exact .leaf h
    | alt _ ih => exact .alt ih
    | swap _ ih => exact .swap ih
    | threshold _ _ ih rest => exact .threshold ih rest
  apply nested_threshold_p2sh_unique_of_observes s run key (convert tree)
  · intro f ty leaf typed
    cases leaf <;> cases typed <;> rfl
  · intro args other gen reuse policy mat f leaf
    exact leaf.observes run gen reuse policy mat

/-- Signature leaves and size-guarded hash/timelock sequences may occur below
any number of threshold and W wrappers admitted by the legacy profile. -/
theorem mixed_nested_threshold_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : ThresholdTree GuardCondition f) : Claim s key .standardCanonicalNonMalleability := by
  apply nested_threshold_p2sh_unique_of_observes s run key tree
  · intro f ty leaf typed
    cases leaf with
    | signature h => cases h <;> cases typed <;> rfl
    | unsigned => cases typed; rfl
  · intro args other gen reuse policy mat f cond
    exact cond.observes run gen reuse policy mat

end LeanMiniscript.Miniscript.Legacy
