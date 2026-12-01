import LeanMiniscript.Extraction.LegacyAndorRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness
open TapscriptRecovery.OrI

private abbrev ev {t root} (s : Spend t root) (f : CoreFragment) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context

theorem BranchEvidence.verify {t root f other} {s : Spend t root} (child : BranchEvidence s other f .B) :
    BranchEvidence s other (.v f) .V := by
  intro xs alt out bs seen ok
  simp only [branchSuffix, reduceCtorEq, ↓reduceIte, List.append_nil] at ok
  obtain ⟨v, inner, truth⟩ := evaluate_verify_input (compileConcrete_balancedControlFlow f) ok
  obtain ⟨w, rest, value, eq, shape, rfl, row⟩ := child seen (by simpa [branchSuffix] using inner)
  obtain ⟨rfl,rfl⟩ := List.cons.inj shape
  change RowEvidence _ _ _ (castToBool v) _ at row
  rw [truth] at row
  exact ⟨w, out, trueElement, eq, rfl, rfl, ⟨⟨row.hit, fun gen _ => row.agrees gen (by simp)⟩, by intro off; contradiction⟩⟩

/-- A verified prefix runs on both projected rows of and_v. False results
therefore need a signature when the prefix is signed or the suffix is forced. -/
theorem BranchEvidence.andV {t root x y other base mx mm} {s : Spend t root}
    (tx : HasType .p2wsh x ⟨.V, mx⟩) (ax : fragmentAllowed x = true) (hx : HasMalleability .p2wsh x mm)
    (left : BranchEvidence s other x .V) (right : BranchEvidence s other y base) :
    BranchEvidence s other (.and_v x y) base := by
  intro xs alt out bs seen ok
  change evaluate _ ((compileConcrete x ++ compileConcrete y) ++ branchSuffix base) _ _ _ _ = _ at ok
  rw [List.append_assoc] at ok
  obtain ⟨mid, aux, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ok
  obtain ⟨u, tail, _, eq, rfl, rfl, rx⟩ := left seen (by simpa [branchSuffix] using first)
  obtain ⟨v, rest, value, frame, shape, rfl, ry⟩ := right (fun b h => seen b (eq ▸ List.mem_append_right _ h)) second
  refine ⟨Witness.combine u v, rest, value, by simp [Witness.combine, Witness.toInitialStack, eq, frame, List.append_assoc],
    shape, rfl, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro on signed
    by_contra no
    have raw := unsigned_combine (rx.unsigned rfl (fun h => no (CheckedSlot.of_child (.left .and_v .here) h)))
      (ry.unsigned on (fun h => no (CheckedSlot.of_child (.right .and_v .here) h)))
    have yes : (satisfactionCandidates (.and_v x y) s.env).unsignedSat = true := unsignedSat_iff_rawUnsigned.mpr raw
    rw [yes] at signed
    contradiction
  · intro expected gen exc
    cases bit : branchValue base value with
    | true =>
      rw [bit] at gen ry
      obtain ⟨a,b,ga,gb,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
      exact congrArg₂ Witness.combine (rx.agrees ga (by simp [branchValue])) (ry.agrees gb (by simp))
    | false =>
      obtain ⟨⟨_, mal, e⟩, _⟩ := exc bit
      cases mal; contradiction
  · intro off m mal forced
    cases mal with
    | and_v hx' hy =>
      obtain rfl := hx.unique hx'
      rcases Bool.or_eq_true_iff.mp forced with sx | fy
      · exact CheckedSlot.of_child (.left .and_v .here) (rx.signedHit rfl
          ((candidateModifiers_of_arity s.env (candidateArity x ax) tx hx).signedSat sx))
      · exact CheckedSlot.of_child (.right .and_v .here) (ry.forced off hy fy)

theorem BranchEvidence.normalize {t root f other} {s : Spend t root} (child : BranchEvidence s other f .B) :
    BranchEvidence s other (.n f) .B := by
  intro xs alt out bs seen ok
  simp only [branchSuffix, reduceCtorEq, ↓reduceIte, List.append_nil] at ok
  obtain ⟨mid, aux, first, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ok
  obtain ⟨w, rest, v, eq, rfl, rfl, row⟩ := child seen (by simpa [branchSuffix] using first)
  cases d : decodeScriptNum v s.flags.script.minimalData maxArithmeticScriptNumBytes with
  | error => simp [evaluate, d] at last
  | ok n =>
    obtain ⟨rfl,rfl⟩ := ExecResult.success.inj (by simpa [evaluate, d] using last)
    refine ⟨w, rest, boolToElement (n != 0), eq, rfl, rfl, ?_⟩
    simp only [branchValue, reduceCtorEq, ↓reduceIte, castToBool_boolToElement, ← decoded_truth d]
    refine ⟨⟨row.hit, fun gen exc => row.agrees gen fun off => ?_⟩, ?_⟩
    · obtain ⟨⟨_, hm, e⟩, absent⟩ := exc off
      cases hm with | n inner => exact ⟨⟨_, inner, e⟩, absent⟩
    · intro off m hm forced
      cases hm with | n inner => exact row.forced off inner forced

theorem BranchEvidence.sizeGuard {t root f other} {s : Spend t root} (mat : CompetingMaterial s other)
    (child : BranchEvidence s other f .B) : BranchEvidence s other (.j f) .B := by
  intro xs alt out bs seen ok
  simp only [branchSuffix, reduceCtorEq, ↓reduceIte, List.append_nil] at ok
  rcases sizeGuard_execution mat seen ok with ⟨tail, rfl, rfl, rfl⟩ | inner
  · refine ⟨[falseElement], tail, falseElement, rfl, rfl, rfl, ⟨⟨by intro h; contradiction, ?_⟩, ?_⟩⟩
    · intro expected selected _
      have base : RawUnsigned (CandidateResult.usable [falseElement] false) := ⟨_, rfl, rfl⟩
      exact Option.some.inj (unsigned_select_left base selected)
    · intro _ m hm forced
      cases hm; contradiction
  · obtain ⟨w, tail, v, eq, shape, rfl, row⟩ := child seen (by simpa [branchSuffix] using inner)
    refine ⟨w, tail, v, eq, shape, rfl, ⟨⟨row.hit, ?_⟩, ?_⟩⟩
    · intro expected sel exc
      cases bit : branchValue .B v with
      | true =>
        rw [bit] at sel row
        exact row.agrees sel (by simp)
      | false =>
        obtain ⟨⟨m, hm, e⟩, absent⟩ := exc bit
        cases hm with | j hx => exact (absent (row.forced bit hx e)).elim
    · intro _ m hm forced
      cases hm; contradiction

/-- The protected W operand is separate from the competitor's original bytes. -/
def WEvidence {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃saved xs alt out bs⦄, (∀ b ∈ xs, b ∈ other) → ev s f (saved :: xs) alt = .success out bs →
    ∃ w : Witness, ∃ rest value, ∃ order : BaseWOutputOrder, xs = w.toInitialStack ++ rest ∧
      out = order.outputs saved value ++ rest ∧ bs = alt ∧ RowEvidence s other f (castToBool value) w

theorem WEvidence.classifies {t root f other} {s : Spend t root} (child : WEvidence s other f) : ClassifiesW s other f := by
  intro w rest alt saved value order seen ok
  obtain ⟨v, tail, top, ord, eq, shape, _, row⟩ := child seen ok
  have same : value = top ∧ rest = tail := by cases order <;> cases ord <;> simp_all [BaseWOutputOrder.outputs]
  obtain ⟨rfl,rfl⟩ := same
  have wire : w = v := by simpa [Witness.toInitialStack] using congrArg List.reverse (List.append_cancel_right eq)
  exact wire ▸ row.toRowAgreement

private theorem wrapEvidence {t root x other b w} {s : Spend t root} (swap : Bool) (row : RowEvidence s other x b w) :
    RowEvidence s other (if swap then .s x else .a x) b w := by
  cases swap <;> (refine ⟨⟨row.hit, fun gen exc => row.agrees gen fun off => ?_⟩, ?_⟩)
  all_goals first
    | obtain ⟨⟨_, hm, e⟩, absent⟩ := exc off; cases hm; exact ⟨⟨_, by assumption, e⟩, absent⟩
    | intro off m hm forced; cases hm; exact row.forced off (by assumption) forced

theorem BranchEvidence.alt {t root x other} {s : Spend t root} (child : BranchEvidence s other x .B) :
    WEvidence s other (.a x) := by
  intro saved xs alt out bs seen ok
  obtain ⟨_, _, mid, input, shape, rfl, inner⟩ := evaluate_alt_child ok
  obtain ⟨rfl,rfl⟩ := List.cons.inj input
  obtain ⟨w, rest, v, eq, rfl, _, row⟩ := child seen (by simpa [branchSuffix] using inner)
  exact ⟨w, rest, v, .savedFirst, eq, shape, rfl, wrapEvidence false row⟩

theorem BranchEvidence.swap {t root x other ty} {s : Spend t root} (child : BranchEvidence s other x .B)
    (typed : HasType .p2wsh (.s x) ty) (allowed : fragmentAllowed x = true) : WEvidence s other (.s x) := by
  intro saved xs alt out bs seen ok
  obtain ⟨_, arg, tail, top, input, shape, rfl, inner⟩ := evaluate_swap_child typed allowed ok
  obtain ⟨rfl,rfl⟩ := List.cons.inj input
  obtain ⟨w, rest, v, eq, output, _, row⟩ := child (xs := [arg]) (by simpa using seen arg (.head _)) (by simpa [branchSuffix] using inner)
  obtain ⟨rfl,rfl⟩ := List.cons.inj output
  exact ⟨w, tail, top, .resultFirst, by simpa using congrArg (· ++ tail) eq, shape, rfl, wrapEvidence true row⟩

private theorem freeModifier {t root other f b w ty m} {s : Spend t root} (row : RowEvidence s other f b w)
    (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true) (mal : HasMalleability .p2wsh f m)
    (absent : ¬CheckedSlot s other f) : (if b then m.s else m.f) = false := by
  cases b
  · exact Bool.eq_false_iff.mpr fun on => absent (row.forced rfl mal on)
  · exact Bool.eq_false_iff.mpr fun on => absent (row.signedHit rfl
      ((candidateModifiers_of_arity s.env (candidateArity f allowed) typed mal).signedSat on))

theorem BranchEvidence.binary {t root x y args other ty m} {s : Spend t root} (disj : Bool)
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (booleanFragment disj x y) root)
    (typed : HasType .p2wsh (booleanFragment disj x y) ty) (mal : HasMalleability .p2wsh (booleanFragment disj x y) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (booleanFragment disj x y) = true)
    (left : BranchEvidence s other x .B) (right : WEvidence s other y) :
    BranchEvidence s other (booleanFragment disj x y) .B := by
  intro xs alt out bs seen ok
  have code : compileConcrete (booleanFragment disj x y) = (compileConcrete x ++ compileConcrete y) ++
      [.op (if disj then .OP_BOOLOR else .OP_BOOLAND)] := by cases disj <;> rfl
  simp only [branchSuffix, reduceCtorEq, ↓reduceIte, List.append_nil, code] at ok
  obtain ⟨_, _, both, last⟩ := evaluate_append_success
    ((compileConcrete_balancedControlFlow x).append (compileConcrete_balancedControlFlow y)) ok
  obtain ⟨_, _, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) both
  obtain ⟨u, tail, a, input, rfl, rfl, rx⟩ := left seen (by simpa [branchSuffix] using first)
  obtain ⟨v, rest, b, order, frame, rfl, rfl, ry⟩ := right (fun z h => seen z (input ▸ List.mem_append_right _ h)) second
  obtain ⟨rfl,rfl⟩ := evaluate_boolean_operands disj order a b last
  refine ⟨Witness.combine u v, rest, _, by simp [input, frame, Witness.combine, Witness.toInitialStack, List.append_assoc],
    rfl, rfl, ?_⟩
  simp only [branchValue, reduceCtorEq, ↓reduceIte, castToBool_boolToElement]
  change RowEvidence s other x (castToBool a) u at rx
  cases disj with
  | true =>
    exact ⟨RowAgreement.orB run gen reuse policy path typed mal nm allowed rx.toRowAgreement ry.toRowAgreement,
      fun _ _ hm h => by cases hm; contradiction⟩
  | false =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    cases typed with
    | and_b tx ty =>
      refine ⟨RowAgreement.andB tx ty ax ay mal nm rx.toRowAgreement ry.toRowAgreement, ?_⟩
      intro off m' hm forced
      cases hm with
      | and_b hx hy =>
        by_contra no
        have fx := freeModifier rx tx ax hx (fun h => no (CheckedSlot.of_child (.left .and_b .here) h))
        have fy := freeModifier ry ty ay hy (fun h => no (CheckedSlot.of_child (.right .and_b .here) h))
        cases ha : castToBool a <;> cases hb : castToBool b <;> simp_all

private abbrev shortBase (keep : Bool) : BaseType := if keep then .B else .V

theorem BranchEvidence.shortCircuit {t root x y args other ty m} {s : Spend t root} (keep : Bool)
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (shortCircuitFragment keep x y) root)
    (typed : HasType .p2wsh (shortCircuitFragment keep x y) ty)
    (mal : HasMalleability .p2wsh (shortCircuitFragment keep x y) m) (nm : m.nonMalleable = true)
    (ax : fragmentAllowed x = true) (left : BranchEvidence s other x .B) (right : BranchEvidence s other y (shortBase keep)) :
    BranchEvidence s other (shortCircuitFragment keep x y) (shortBase keep) := by
  have paths : FragmentPath x (shortCircuitFragment keep x y) ∧ FragmentPath y (shortCircuitFragment keep x y) := by
    cases keep
    · exact ⟨.left .or_c .here, .right .or_c .here⟩
    · exact ⟨.left .or_d .here, .right .or_d .here⟩
  have keys : (shortCircuitFragment keep x y).keys = x.keys ++ y.keys := by cases keep <;> rfl
  have apart := (List.pairwise_append.mp (keys ▸ path.noDup run.typedKeys)).2.2
  have dx : (satisfactionCandidates x s.env).dsat.Unconditional ∧ Expressive x := by
    cases keep <;> cases typed <;> cases mal
    all_goals
      rename_i hx hy
      simp only [Bool.and_eq_true] at nm
      exact ⟨(candidateModifiers_of_arity s.env (candidateArity x ax) (by assumption) hx).expressiveDsat
        nm.1.1.1 nm.1.2, ⟨_, hx, nm.1.2⟩⟩
  have satEq : (satisfactionCandidates (shortCircuitFragment keep x y) s.env).sat =
      (satisfactionCandidates x s.env).sat.select ((satisfactionCandidates x s.env).dsat.combine (satisfactionCandidates y s.env).sat) := by
    cases keep <;> rfl
  have fallback {expected} (sel : satisfy (shortCircuitFragment keep x y) s.env = some expected)
      (raw : RawUnsigned ((satisfactionCandidates x s.env).dsat.combine (satisfactionCandidates y s.env).sat) ∨
        CheckedSlot s other y) : ((satisfactionCandidates x s.env).dsat.combine (satisfactionCandidates y s.env).sat).usableWitness? = some expected := by
    rcases raw with raw | hit
    · unfold satisfy at sel
      exact unsigned_select_right raw (satEq ▸ sel)
    · obtain ⟨w, eq, row⟩ := checked_shortCircuit_arm run gen reuse policy.strictEnc path dx.1.canonicalWhenUsable false hit
      exact Option.some.inj (eq.symm.trans sel) ▸ row
  have suffix : branchSuffix (shortBase keep) = [] := by cases keep <;> rfl
  intro xs alt out bs seen ok
  rw [suffix, List.append_nil] at ok
  have layout : ∃ tail, compileConcrete (shortCircuitFragment keep x y) = compileConcrete x ++ tail := by
    cases keep <;> simp [shortCircuitFragment, compileConcrete, compileWithKeyHash, List.append_assoc]
  obtain ⟨_, eq⟩ := layout
  obtain ⟨_, _, guard, _⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) (eq ▸ ok)
  obtain ⟨u, mid, a, input, rfl, rfl, rx⟩ := left seen (by simpa [branchSuffix] using guard)
  change RowEvidence s other x (castToBool a) u at rx
  have route := (evaluate_shortCircuit_after (y := y) keep guard).symm.trans ok
  cases on : castToBool a with
  | true =>
    rw [on] at rx route
    simp only [if_true, ExecResult.success.injEq] at route
    refine ⟨u, mid, a, input, by cases keep <;> exact route.1.symm, route.2.symm, ?_⟩
    have bit : branchValue (shortBase keep) a = true := by cases keep <;> simp [shortBase, branchValue, on]
    rw [bit]
    refine ⟨⟨?_, ?_⟩, by intro off; contradiction⟩
    · intro _ signed
      by_contra absent
      have raw := unsigned_select_left_raw (right := (satisfactionCandidates x s.env).dsat.combine (satisfactionCandidates y s.env).sat)
        (rx.unsigned rfl (fun h => absent (CheckedSlot.of_child paths.1 h)))
      rw [← satEq] at raw
      rw [unsignedSat_iff_rawUnsigned.mpr raw] at signed
      contradiction
    · intro expected sel _
      apply rx.agrees (bit := true) (expected := expected) _ (by simp)
      by_cases hit : CheckedSlot s other x
      · obtain ⟨w, eq, row⟩ := checked_shortCircuit_arm run gen reuse policy.strictEnc path dx.1.canonicalWhenUsable true hit
        exact Option.some.inj (eq.symm.trans sel) ▸ row
      · unfold generatedRow satisfy at sel ⊢
        simp only [if_true] at sel ⊢
        exact unsigned_select_left (rx.unsigned rfl hit) (satEq ▸ sel)
  | false =>
    rw [on] at rx route
    simp only [Bool.false_eq_true, ↓reduceIte] at route
    obtain ⟨v, rest, value, frame, shape, rfl, ry⟩ := right
      (fun b h => seen b (input ▸ List.mem_append_right _ h)) (by simpa [suffix] using route)
    refine ⟨Witness.combine u v, rest, value, by simp [input, frame, Witness.combine, Witness.toInitialStack, List.append_assoc],
      shape, rfl, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro yes signed
      by_contra absent
      obtain ⟨d, eq, flag, _⟩ := dx.1
      have raw := unsigned_select_right_raw (left := (satisfactionCandidates x s.env).sat)
        (unsigned_combine ⟨d, eq, flag⟩ (ry.unsigned yes (fun h => absent (CheckedSlot.of_child paths.2 h))))
      rw [← satEq] at raw
      rw [unsignedSat_iff_rawUnsigned.mpr raw] at signed
      contradiction
    · intro expected sel exc
      cases bit : branchValue (shortBase keep) value with
      | true =>
        rw [bit] at ry sel
        have own := fallback sel (by
          by_cases hit : CheckedSlot s other y
          · exact Or.inr hit
          · obtain ⟨d, eq, flag, _⟩ := dx.1
            exact Or.inl (unsigned_combine ⟨d, eq, flag⟩ (ry.unsigned rfl hit)))
        obtain ⟨i,j,di,sj,wire⟩ := CandidateResult.combine_usableWitness_iff.mp own
        have no := excludesDsatSlot run gen reuse policy.strictEnc path paths.2 paths.1
          (fun k hx hy => apart k hx k hy rfl) sel sj di dx.1.canonicalWhenUsable
          (fun b h => List.mem_append.mp (by simpa only [wire, Witness.combine] using h))
        exact wire.symm ▸ congrArg₂ Witness.combine (rx.agrees di (fun _ => ⟨dx.2, no⟩)) (ry.agrees sj (by simp))
      | false =>
        cases keep with
        | false => contradiction
        | true =>
          obtain ⟨⟨_, hm, e⟩, absent⟩ := exc bit
          cases hm with
          | or_d _ hy =>
            rw [bit] at sel ry
            obtain ⟨i,j,di,dj,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp sel
            exact congrArg₂ Witness.combine (rx.agrees di (fun _ => ⟨dx.2, fun h => absent (CheckedSlot.of_child paths.1 h)⟩))
              (ry.agrees dj (fun _ => ⟨⟨_, hy, e⟩, fun h => absent (CheckedSlot.of_child paths.2 h)⟩))
    · intro off m' hm forced
      cases keep with
      | false => contradiction
      | true => cases hm with | or_d _ hy => exact CheckedSlot.of_child paths.2 (ry.forced off hy forced)

end LeanMiniscript.Miniscript.Legacy
