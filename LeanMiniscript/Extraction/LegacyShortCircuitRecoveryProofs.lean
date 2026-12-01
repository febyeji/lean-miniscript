import LeanMiniscript.Extraction.LegacyNestedThresholdRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness
open TapscriptRecovery.OrI TapscriptRecovery.Dsat

private abbrev evalAt {t root} (s : Spend t root) (code : Script) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) code xs alt s.flags.script s.context

private theorem shortPaths {root x y keep} (path : FragmentPath (shortCircuitFragment keep x y) root) :
    FragmentPath x root ∧ FragmentPath y root := by
  cases keep
  · exact ⟨(FragmentPath.left .or_c .here).trans path, (FragmentPath.right .or_c .here).trans path⟩
  · exact ⟨(FragmentPath.left .or_d .here).trans path, (FragmentPath.right .or_d .here).trans path⟩

private theorem satChoice (env : SatEnv) (keep : Bool) (x y : CoreFragment) :
    (satisfactionCandidates (shortCircuitFragment keep x y) env).sat =
      (satisfactionCandidates x env).sat.select ((satisfactionCandidates x env).dsat.combine (satisfactionCandidates y env).sat) := by
  cases keep <;> rfl

private abbrev shortArm (env : SatEnv) (x y : CoreFragment) (left : Bool) :=
  if left then (satisfactionCandidates x env).sat
  else (satisfactionCandidates x env).dsat.combine (satisfactionCandidates y env).sat

/-- A checked left-hand signature cannot occur in the canonical dissatisfaction
used to reach the right arm. A checked right-hand signature cannot occur in
the satisfaction that skips that arm. -/
private theorem checkedArm {t root x y keep args other} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath (shortCircuitFragment keep x y) root)
    (canonical : (satisfactionCandidates x s.env).dsat.CanonicalWhenUsable) (left : Bool)
    (hit : CheckedSlot s other (if left then x else y)) :
    ∃ w, satisfy (shortCircuitFragment keep x y) s.env = some w ∧ (shortArm s.env x y left).usableWitness? = some w := by
  obtain ⟨sig, seen, key, hk, check⟩ := hit
  have keys : (shortCircuitFragment keep x y).keys = x.keys ++ y.keys := by cases keep <;> rfl
  have member : key ∈ (shortCircuitFragment keep x y).keys := by rw [keys]; cases left <;> simp_all
  have enc := P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok check
  have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes s.context.sigHash).mp
    (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true check)
  obtain ⟨c, row, usable, _, published⟩ :=
    signature_discloses_child_satisfaction run gen reuse strict path seen member enc valid
  have selected : satisfy (shortCircuitFragment keep x y) s.env = some c.witness := by
    simp [satisfy, row, CandidateResult.usableWitness?, usable]
  have nd := path.noDup run.typedKeys
  rw [keys] at nd
  have apart := (List.pairwise_append.mp nd).2.2
  obtain ⟨px, py⟩ := shortPaths path
  have source {f w} (sub : FragmentPath f root) (sel : satisfy f s.env = some w) (mem : sig ∈ w) :=
    (checked_source_signature run reuse strict seen (path.keys _ member) sub.keys sub.locks (satisfy_material sel _ mem) enc valid).1
  refine ⟨c.witness, selected, ?_⟩
  unfold satisfy at selected
  rw [satChoice] at selected
  rcases CandidateResult.select_usableWitness_cases selected with first | second
  · cases left with
    | true => exact first
    | false => exact (apart key (source px first published) key hk rfl).elim
  · cases left with
    | false => exact second
    | true =>
      obtain ⟨u, v, hu, hv, wire⟩ := CandidateResult.combine_usableWitness_iff.mp second
      rw [wire] at published
      rcases List.mem_append.mp published with inRight | inDsat
      · exact (apart key hk key (source py hv inRight) rfl).elim
      · obtain ⟨empty, one, notKey⟩ := checked_signature_roles run strict enc valid
        cases eq : (satisfactionCandidates x s.env).dsat with
        | impossible => simp [eq, CandidateResult.usableWitness?] at hu
        | candidate d =>
          cases status : d.status <;> simp [eq, CandidateResult.usableWitness?, status] at hu
          subst u
          exact (canonical_dsat_items x s.env (P := fun b => sig ≠ b) empty one
            (fun k h => notKey k (px.keys _ h)) d eq status (canonical d eq status) sig inDsat rfl).elim

private theorem unsignedFlag {pair : CandidatePair} : pair.unsignedSat = true ↔ RawUnsigned pair.sat := by
  cases eq : pair.sat <;> simp [CandidatePair.unsignedSat, RawUnsigned, eq]

/-- Recover the generated short-circuit row from the observed arm. A signed
arm is fixed by disclosure. An unsigned arm has priority over the signed
alternative under the malleability rule for or_c and or_d. -/
private theorem shortRow {t root x y keep args other w} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath (shortCircuitFragment keep x y) root)
    (dsat : (satisfactionCandidates x s.env).dsat.Unconditional)
    (signed : (satisfactionCandidates x s.env).sat.Signed ∨ (satisfactionCandidates y s.env).sat.Signed)
    (left : Bool) (own : (shortArm s.env x y left).usableWitness? = some w)
    (checked : (satisfactionCandidates (if left then x else y) s.env).unsignedSat = false →
      CheckedSlot s other (if left then x else y)) : CompetingRow s other (shortCircuitFragment keep x y) true w := by
  by_cases hit : CheckedSlot s other (if left then x else y)
  · obtain ⟨expected, selected, observed⟩ := checkedArm run gen reuse strict path dsat.canonicalWhenUsable left hit
    obtain rfl := Option.some.inj (own.symm.trans observed)
    refine ⟨selected, fun _ _ => ?_⟩
    obtain ⟨sig, seen, key, hk, check⟩ := hit
    exact ⟨sig, seen, key, by cases keep <;> cases left <;> simp_all [shortCircuitFragment, CoreFragment.keys], check⟩
  · have flag : (satisfactionCandidates (if left then x else y) s.env).unsignedSat = true := by
      cases h : (satisfactionCandidates (if left then x else y) s.env).unsignedSat
      · exact (hit (checked h)).elim
      · rfl
    have raw := unsignedFlag.mp flag
    suffices selected : (satisfactionCandidates (shortCircuitFragment keep x y) s.env).sat = shortArm s.env x y left ∧
        RawUnsigned (shortArm s.env x y left) by
      exact ⟨by simpa [generatedRow, satisfy, selected.1] using own, fun _ h =>
        False.elim (Bool.noConfusion ((unsignedFlag.mpr (selected.1 ▸ selected.2)).symm.trans h))⟩
    rw [satChoice]
    cases left with
    | true =>
      rcases signed with sx | sy
      · obtain ⟨c, eq, unsigned⟩ := raw
        exact False.elim (Bool.noConfusion (unsigned.symm.trans (sx c eq)))
      · exact ⟨rawUnsigned_select_signed_eq raw sy.combine_right, raw⟩
    | false =>
      rcases signed with sx | sy
      · obtain ⟨c, eq, unsigned, _⟩ := dsat
        have together := unsigned_combine (show RawUnsigned (satisfactionCandidates x s.env).dsat from ⟨c, eq, unsigned⟩) raw
        exact ⟨signed_select_rawUnsigned_eq sx together, together⟩
      · obtain ⟨c, eq, unsigned⟩ := raw
        exact False.elim (Bool.noConfusion (unsigned.symm.trans (sy c eq)))

/-- A B child returns a bit on the main stack. A V child can only return
successfully on its true row and leaves the remaining stack exposed. -/
def BranchRows {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) (returns : Bool) : Prop :=
  ∀ ⦃xs alt out bs⦄, (∀ b ∈ xs, b ∈ other) → evalAt s (compileConcrete f) xs alt = .success out bs →
    ∃ bit w tail, xs = w.reverse ++ tail ∧ out = branchOutput returns bit ++ tail ∧ bs = alt ∧
      (returns = false → bit = true) ∧ CompetingRow s other f bit w

theorem BranchRows.boolean {t root other f} {s : Spend t root} :
    BranchRows s other f true ↔ ObservesB s other f := by
  constructor
  · intro obs xs alt out bs seen ok
    obtain ⟨b, w, tail, input, output, rfl, _, row⟩ := obs seen ok
    exact ⟨b, w, tail, input, output, rfl, row⟩
  · intro obs xs alt out bs seen ok
    obtain ⟨b, w, tail, input, output, rfl, row⟩ := obs seen ok
    exact ⟨b, w, tail, input, output, rfl, by simp, row⟩

theorem BranchRows.verify {t root other f} {s : Spend t root} (obs : ObservesB s other f) :
    BranchRows s other (.v f) false := by
  intro xs alt out bs seen ok
  obtain ⟨top, inner, truth⟩ := evaluate_verify_input (compileConcrete_balancedControlFlow f) ok
  obtain ⟨bit, w, tail, eq, shape, rfl, row⟩ := obs seen inner
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  obtain rfl : bit = true := by simpa using truth
  exact ⟨true, w, _, eq, rfl, rfl, by simp, ⟨row.generated, row.checked⟩⟩

theorem BranchRows.unsigned {t root other f} {s : Spend t root} (guards : UnsignedGuards f) (run : Run s)
    (mat : CompetingMaterial s other) (path : FragmentPath f root) (allowed : fragmentAllowed f = true) :
    BranchRows s other f false := by
  intro xs alt out bs seen ok
  obtain ⟨w, gen, eq, rfl⟩ := guards.input run mat path allowed seen ok
  exact ⟨true, w, out, eq, rfl, rfl, by simp,
    by simp [generatedRow, satisfy, gen, CandidateResult.usable, CandidateResult.usableWitness?],
    by simp [CandidatePair.unsignedSat, gen, CandidateResult.usable]⟩

private theorem shortSecurity {x y keep ty m} (env : SatEnv)
    (typed : HasType .p2wsh (shortCircuitFragment keep x y) ty)
    (mal : HasMalleability .p2wsh (shortCircuitFragment keep x y) m) (nm : m.nonMalleable = true)
    (ax : fragmentAllowed x = true) (ay : fragmentAllowed y = true) :
    (satisfactionCandidates x env).dsat.Unconditional ∧
      ((satisfactionCandidates x env).sat.Signed ∨ (satisfactionCandidates y env).sat.Signed) := by
  cases keep <;> cases typed <;> cases mal
  all_goals
    rename_i hx hy
    have left := candidateModifiers_of_arity env (candidateArity x ax) (by assumption) hx
    have right := candidateModifiers_of_arity env (candidateArity y ay) (by assumption) hy
    simp only [Bool.and_eq_true, Bool.or_eq_true] at nm
    exact ⟨left.expressiveDsat nm.1.1.1 nm.1.2, nm.2.imp left.signedSat right.signedSat⟩

/-- Recover both short-circuit forms. A true guard consumes all arguments of
the left alternative. A false guard contributes its dissatisfaction and the
right child consumes the following argument block. -/
theorem BranchRows.shortCircuit {t root other args keep x y ty m} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (shortCircuitFragment keep x y) root)
    (typed : HasType .p2wsh (shortCircuitFragment keep x y) ty)
    (mal : HasMalleability .p2wsh (shortCircuitFragment keep x y) m) (nm : m.nonMalleable = true)
    (ax : fragmentAllowed x = true) (ay : fragmentAllowed y = true)
    (obsX : ObservesB s other x) (obsY : BranchRows s other y keep) :
    BranchRows s other (shortCircuitFragment keep x y) keep := by
  intro xs alt out bs seen ok
  obtain ⟨dsat, signed⟩ := shortSecurity s.env typed mal nm ax ay
  have code : ∃ tail, compileConcrete (shortCircuitFragment keep x y) = compileConcrete x ++ tail := by
    cases keep <;> simp [shortCircuitFragment, compileConcrete, compileWithKeyHash, List.append_assoc]
  obtain ⟨suffix, layout⟩ := code
  have whole := ok
  rw [layout] at ok
  obtain ⟨mid, aux, guard, _⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ok
  obtain ⟨b, u, rest, input, rfl, rfl, row⟩ := obsX seen guard
  have route := (evaluate_shortCircuit_after (y := y) keep guard).symm.trans whole
  cases b with
  | true =>
    simp only [show castToBool (boolToElement true) = true from rfl, if_true] at route
    exact ⟨true, u, rest, input, (ExecResult.success.inj route).1.symm, (ExecResult.success.inj route).2.symm,
      by simp, shortRow run gen reuse policy.strictEnc path dsat signed true row.generated (row.checked rfl)⟩
  | false =>
    simp only [show castToBool (boolToElement false) = false from rfl, Bool.false_eq_true, ↓reduceIte] at route
    obtain ⟨b, v, tail, frame, output, rfl, verified, right⟩ :=
      obsY (fun b h => seen b (input ▸ List.mem_append_right _ h)) route
    refine ⟨b, Witness.combine u v, tail, by simp [input, frame, Witness.combine, List.append_assoc],
      output, rfl, verified, ?_⟩
    cases b with
    | true =>
      exact shortRow run gen reuse policy.strictEnc path dsat signed false
        (CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, row.generated, right.generated, rfl⟩) (right.checked rfl)
    | false =>
      cases keep with
      | false => contradiction
      | true => exact ⟨CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, row.generated, right.generated, rfl⟩, by simp⟩

/-- A completed V prefix contributes its verified row before the second
child. When both true rows are unsigned their combination is unsigned. -/
theorem BranchRows.andV {t root other x y returns} {s : Spend t root}
    (left : BranchRows s other x false) (right : BranchRows s other y returns) :
    BranchRows s other (.and_v x y) returns := by
  intro xs alt out bs seen ok
  obtain ⟨mid, aux, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ok
  obtain ⟨b, u, tail, eq, rfl, rfl, forced, rx⟩ := left seen first
  obtain rfl := forced rfl
  obtain ⟨bit, v, rest, frame, output, rfl, verified, ry⟩ :=
    right (fun b h => seen b (eq ▸ List.mem_append_right _ h)) second
  refine ⟨bit, Witness.combine u v, rest, by simp [eq, frame, Witness.combine, List.append_assoc], output, rfl,
    verified, ?_, ?_⟩
  · cases bit
    · exact CandidateResult.markNonCanonical_usableWitness_iff.mpr
        (CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, rx.generated, ry.generated, rfl⟩)
    · exact CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, rx.generated, ry.generated, rfl⟩
  · rintro rfl signed
    cases a : (satisfactionCandidates x s.env).unsignedSat with
    | false =>
      obtain ⟨sig, mem, k, hk, ck⟩ := rx.checked rfl a
      exact ⟨sig, mem, k, List.mem_append_left _ hk, ck⟩
    | true =>
      cases b : (satisfactionCandidates y s.env).unsignedSat with
      | false =>
        obtain ⟨sig, mem, k, hk, ck⟩ := ry.checked rfl b
        exact ⟨sig, mem, k, List.mem_append_right _ hk, ck⟩
      | true =>
        have both : (satisfactionCandidates (.and_v x y) s.env).unsignedSat = true :=
          unsignedFlag.mpr (unsigned_combine (unsignedFlag.mp a) (unsignedFlag.mp b))
        rw [both] at signed
        contradiction

/-- B and V programs with both short-circuit forms, verified sequences,
and signed or signature-free conditions. -/
inductive ShortCircuitProgram : CoreFragment → Bool → Prop where
  | condition {f} : GuardCondition f → ShortCircuitProgram f true
  | unsigned {f} : UnsignedGuards f → ShortCircuitProgram f false
  | verify {f} : ShortCircuitProgram f true → ShortCircuitProgram (.v f) false
  | andV {x y b} : ShortCircuitProgram x false → ShortCircuitProgram y b → ShortCircuitProgram (.and_v x y) b
  | choice {x y} (keep : Bool) : ShortCircuitProgram x true → ShortCircuitProgram y keep →
      ShortCircuitProgram (shortCircuitFragment keep x y) keep

theorem ShortCircuitProgram.rows {t root other args f returns ty m} {s : Spend t root}
    (prog : ShortCircuitProgram f returns) (run : Run s) (gen : satisfyFinal root s.env = some args)
    (reuse : Reuse s args other) (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true) (typed : HasType .p2wsh f ty)
    (mal : HasMalleability .p2wsh f m) (nm : m.nonMalleable = true) : BranchRows s other f returns := by
  induction prog generalizing ty m with
  | condition leaf => exact BranchRows.boolean.mpr (leaf.observes run gen reuse policy mat path allowed)
  | unsigned guards => exact BranchRows.unsigned guards run mat path allowed
  | verify _ ih =>
    cases typed with
    | v_wrap tx =>
      cases mal with
      | v hm => exact .verify (BranchRows.boolean.mp (ih ((FragmentPath.wrapper .v .here).trans path) allowed tx hm nm))
  | andV _ _ ix iy =>
    cases typed with
    | and_v tx ty _ =>
      cases mal with
      | and_v hx hy =>
        obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
        obtain ⟨nx, ny⟩ := Bool.and_eq_true_iff.mp nm
        exact .andV (ix ((FragmentPath.left .and_v .here).trans path) ax tx hx nx)
          (iy ((FragmentPath.right .and_v .here).trans path) ay ty hy ny)
  | @choice x y keep _ _ ix iy =>
    obtain ⟨px, py⟩ := shortPaths path
    have axay : fragmentAllowed x = true ∧ fragmentAllowed y = true := by
      cases keep <;> exact Bool.and_eq_true_iff.mp allowed
    apply BranchRows.shortCircuit run gen reuse policy path typed mal nm axay.1 axay.2
    all_goals cases keep <;> cases typed <;> cases mal
    all_goals simp only [Bool.and_eq_true] at nm
    all_goals first
      | exact BranchRows.boolean.mp (ix px axay.1 (by assumption) (by assumption) nm.1.1.1)
      | exact iy py axay.2 (by assumption) (by assumption) nm.1.1.2

private theorem thresholdMemberType {k fs ty} (typed : HasType .p2wsh (.thresh k fs) ty) {f}
    (member : f ∈ fs) : ∃ ct, HasType .p2wsh f ct := by
  cases typed with
  | thresh tx _ _ ts shape _ _ =>
    rcases List.mem_cons.mp member with rfl | h
    · exact ⟨_, tx⟩
    · obtain ⟨_, ct, _⟩ := threshold_rest_member_type ts shape _ h
      exact ⟨_, ct⟩

/-- Every descendant of a typed nonmalleable root inherits a correctness
type and a nonmalleable modifier derivation. Legacy allows both SEC widths. -/
theorem child_static_of_path {f root ty m} (path : FragmentPath f root) (typed : HasType .p2wsh root ty)
    (mal : HasMalleability .p2wsh root m) (nm : m.nonMalleable = true) :
    ∃ ty m, HasType .p2wsh f ty ∧ HasMalleability .p2wsh f m ∧ m.nonMalleable = true := by
  induction path generalizing ty m with
  | here => exact ⟨_, _, typed, mal, nm⟩
  | wrapper op _ ih =>
    cases op <;> cases typed <;> cases mal
    all_goals apply ih (by assumption) (by assumption); exact nm
  | left op _ ih | right op _ ih =>
    cases op <;> cases typed <;> cases mal
    all_goals simp only [Bool.and_eq_true] at nm
    all_goals apply ih (by assumption) (by assumption); tauto
  | condition _ ih | thenBranch _ ih | elseBranch _ ih =>
    cases typed
    cases mal
    simp only [Bool.and_eq_true] at nm
    apply ih (by assumption) (by assumption)
    tauto
  | @threshold x k before after _ ih =>
    have member : x ∈ before ++ x :: after := List.mem_append_right _ (.head _)
    obtain ⟨_, ct⟩ := thresholdMemberType typed member
    obtain ⟨_, cm, cn, _⟩ := threshold_child_modifiers mal nm member
    exact ih ct cm cn

theorem ShortCircuitProgram.observes {t root other args f} {s : Spend t root} (prog : ShortCircuitProgram f true)
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true) : ObservesB s other f := by
  obtain ⟨_, mal, nm, _⟩ := run.malleability
  obtain ⟨_, _, ct, cm, cn⟩ := child_static_of_path path s.compiled.typed mal nm
  exact BranchRows.boolean.mp (prog.rows run gen reuse policy mat path allowed ct cm cn)

/-- Bytewise scriptSig uniqueness for standard P2SH spends with nested
or_d, or_c, and_v, verified guards and signature-free paths. -/
theorem short_circuit_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (prog : ShortCircuitProgram f true) : Claim s key .standardCanonicalNonMalleability := by
  apply p2sh_unique_of_competing_recovery s run key
  intro args other gen reuse policy mat w selected xs alt out bs seen ok rest final
  obtain ⟨top, rfl, truth⟩ := final
  obtain ⟨m, mal, nm, _⟩ := run.malleability
  obtain ⟨bit, v, tail, eq, shape, rfl, row⟩ := BranchRows.boolean.mp
    (prog.rows run gen reuse policy mat .here s.compiled.allowed s.compiled.typed mal nm) seen ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  obtain rfl : bit = true := by simpa using truth
  obtain rfl := Option.some.inj (row.generated.symm.trans selected)
  exact ⟨eq, rfl⟩

private theorem ShortCircuitProgram.base {f b ty} (prog : ShortCircuitProgram f b) (typed : HasType .p2wsh f ty)
    (returns : b = true) : ty.base = .B := by
  induction prog generalizing ty with
  | condition cond =>
    cases cond with
    | signature leaf => cases leaf <;> cases typed <;> rfl
    | unsigned => cases typed; rfl
  | unsigned | verify => contradiction
  | andV _ _ _ ih =>
    cases typed with | @and_v _ _ _ rt _ ct _ => exact (ih (ty := rt) ct returns)
  | choice keep _ _ _ _ => subst keep; cases typed; rfl

/-- The conditions tested inside a compound key may themselves be nested
short circuits, each with its own recovered argument block. -/
theorem short_circuit_key_p2sh_unique {f} (s : Spend .p2sh (.c f)) (run : Run s) (key : CoreKeyPathChecker)
    (prog : CompoundKeyProgram (fun x => ShortCircuitProgram x true) f) : Claim s key .standardCanonicalNonMalleability :=
  compound_key_p2sh_unique_of_observes s run key prog fun {_ _} gen reuse policy mat {_} child =>
    child.observes run gen reuse policy mat

/-- Thresholds at arbitrary depth can recover signed and unsigned choices
made inside their short-circuit children. -/
theorem short_circuit_threshold_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : ThresholdTree (fun x => ShortCircuitProgram x true) f) : Claim s key .standardCanonicalNonMalleability :=
  nested_threshold_p2sh_unique_of_observes s run key tree (fun {_ _} child typed => child.base typed rfl)
    fun {_ _} gen reuse policy mat {_} child => child.observes run gen reuse policy mat

end LeanMiniscript.Miniscript.Legacy
