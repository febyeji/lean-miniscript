import LeanMiniscript.Extraction.LegacyShortCircuitRecoveryProofs
import LeanMiniscript.Extraction.TapscriptRecovery.BooleanAgreement

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness
open TapscriptRecovery.OrI TapscriptRecovery.OrBComplete

/-- A checked signature for the dissatisfied child cannot be present in
either its canonical negative row or its sibling's satisfaction. -/
theorem excludesDsatSlot {t root parent pos neg args other expected u v} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath parent root)
    (pp : FragmentPath pos parent) (pn : FragmentPath neg parent)
    (sep : ∀ k ∈ neg.keys, k ∉ pos.keys)
    (selected : satisfy parent s.env = some expected)
    (sat : satisfy pos s.env = some u) (dsat : dissatisfy neg s.env = some v)
    (canonical : (satisfactionCandidates neg s.env).dsat.CanonicalWhenUsable)
    (items : ∀ b ∈ expected, b ∈ u ∨ b ∈ v) : ¬CheckedSlot s other neg := by
  rintro ⟨sig, seen, key, hk, check⟩
  have enc := P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok check
  have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes s.context.sigHash).mp
    (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true check)
  have mem := signature_in_child_satisfaction run gen reuse strict path selected seen (pn.keys _ hk) enc valid
  rcases items sig mem with hm | hm
  · have sub := pp.trans path
    exact sep key hk (checked_source_signature run reuse strict seen ((pn.trans path).keys _ hk) sub.keys sub.locks
      (satisfy_material sat _ hm) enc valid).1
  · obtain ⟨empty, one, notKey⟩ := checked_signature_roles run strict enc valid
    unfold dissatisfy at dsat
    cases eq : (satisfactionCandidates neg s.env).dsat with
    | impossible => simp [eq, CandidateResult.usableWitness?] at dsat
    | candidate c =>
      cases status : c.status <;> simp [eq, CandidateResult.usableWitness?, status] at dsat
      subst v
      exact canonical_dsat_items neg s.env (P := fun b => sig ≠ b) empty one
        (fun k h => notKey k ((pn.trans path).keys _ h)) c eq status (canonical c eq status) sig hm rfl

theorem RowAgreement.unsigned {t root f b w other} {s : Spend t root} (row : RowAgreement s other f b w)
    (truth : b = true) (absent : ¬CheckedSlot s other f) : RawUnsigned (satisfactionCandidates f s.env).sat := by
  apply unsignedSat_iff_rawUnsigned.mp
  cases flag : (satisfactionCandidates f s.env).unsignedSat
  · exact (absent (row.hit truth flag)).elim
  · rfl

private theorem orSecurity {x y ty m} (env : SatEnv) (typed : HasType .p2wsh (.or_b x y) ty)
    (mal : HasMalleability .p2wsh (.or_b x y) m) (nm : m.nonMalleable = true)
    (allowed : fragmentAllowed (.or_b x y) = true) :
    (satisfactionCandidates x env).dsat.Unconditional ∧ (satisfactionCandidates y env).dsat.Unconditional ∧
      ((satisfactionCandidates x env).sat.Signed ∨ (satisfactionCandidates y env).sat.Signed) ∧
      Expressive x ∧ Expressive y := by
  obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
  cases typed with
  | or_b tx _ ty _ =>
    cases mal with
    | or_b hx hy =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at nm
      have left := candidateModifiers_of_arity env (candidateArity x ax) tx hx
      have right := candidateModifiers_of_arity env (candidateArity y ay) ty hy
      exact ⟨left.expressiveDsat nm.1.1.1.1 nm.1.1.2, right.expressiveDsat nm.1.1.1.2 nm.1.2,
        nm.2.imp left.signedSat right.signedSat, ⟨_, hx, nm.1.1.2⟩, ⟨_, hy, nm.1.2⟩⟩

private theorem orAgreement {t root x y args other u v bx by' expected} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath (.or_b x y) root)
    (dx : (satisfactionCandidates x s.env).dsat.Unconditional) (dy : (satisfactionCandidates y s.env).dsat.Unconditional)
    (ex : Expressive x) (ey : Expressive y)
    (rx : RowAgreement s other x bx u) (ry : RowAgreement s other y by' v) (truth : (bx || by') = true)
    (sel : satisfy (.or_b x y) s.env = some expected) : Witness.combine u v = expected := by
  have apart := (List.pairwise_append.mp (path.noDup run.typedKeys)).2.2
  rcases TapscriptRecovery.BooleanRows.or_b_candidate_rows sel with
    ⟨sx, dy', wire, sat, dsat, excluded⟩ | ⟨dx', sy, wire, dsat, sat, excluded⟩
  · have absent := excludesDsatSlot run gen reuse strict path (.left .or_b .here) (.right .or_b .here)
      (fun k hy hx => apart k hx k hy rfl) sel sat dsat dy.canonicalWhenUsable
      (fun b h => (List.mem_append.mp (wire ▸ h)).symm)
    have off : by' = false := by
      cases by'
      · rfl
      · obtain ⟨c, eq, flag, _⟩ := dx
        exact (excluded (unsigned_combine ⟨c, eq, flag⟩ (ry.unsigned rfl absent))).elim
    subst by'
    obtain rfl : bx = true := by simpa using truth
    exact wire.symm ▸ congrArg₂ Witness.combine (rx.agrees sat (by simp)) (ry.agrees dsat (fun _ => ⟨ey, absent⟩))
  · have absent := excludesDsatSlot run gen reuse strict path (.right .or_b .here) (.left .or_b .here)
      (fun k hx hy => apart k hx k hy rfl) sel sat dsat dx.canonicalWhenUsable
      (fun b h => List.mem_append.mp (wire ▸ h))
    have off : bx = false := by
      cases bx
      · rfl
      · obtain ⟨c, eq, flag, _⟩ := dy
        exact (excluded (unsigned_combine (rx.unsigned rfl absent) ⟨c, eq, flag⟩)).elim
    subst bx
    obtain rfl : by' = true := by simpa using truth
    exact wire.symm ▸ congrArg₂ Witness.combine (rx.agrees dsat (fun _ => ⟨ex, absent⟩)) (ry.agrees sat (by simp))

theorem CheckedSlot.of_child {t root other f p} {s : Spend t root} (sub : FragmentPath f p)
    (hit : CheckedSlot s other f) : CheckedSlot s other p := by
  obtain ⟨sig, seen, key, hk, ck⟩ := hit
  exact ⟨sig, seen, key, sub.keys _ hk, ck⟩

/-- A false BOOLOR forces both children false. On a true result, disclosure
or an unsigned alternative identifies the generator's chosen operand. -/
theorem RowAgreement.orB {t root args other x y bx by' u v ty m} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.or_b x y) root)
    (typed : HasType .p2wsh (.or_b x y) ty) (mal : HasMalleability .p2wsh (.or_b x y) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.or_b x y) = true)
    (rx : RowAgreement s other x bx u) (ry : RowAgreement s other y by' v) :
    RowAgreement s other (.or_b x y) (bx || by') (Witness.combine u v) := by
  obtain ⟨dx, dy, _, ex, ey⟩ := orSecurity s.env typed mal nm allowed
  constructor
  · intro truth signed
    by_contra absent
    suffices raw : RawUnsigned (satisfactionCandidates (.or_b x y) s.env).sat by
      rw [unsignedSat_iff_rawUnsigned.mpr raw] at signed
      contradiction
    apply unsigned_select_left_raw
    rcases Bool.or_eq_true_iff.mp truth with hx | hy
    · obtain ⟨d, eq, free, _⟩ := dy
      exact unsigned_select_left_raw (unsigned_combine
        (rx.unsigned hx (fun h => absent (CheckedSlot.of_child (.left .or_b .here) h))) ⟨d, eq, free⟩)
    · obtain ⟨d, eq, free, _⟩ := dx
      exact unsigned_select_right_raw (unsigned_combine ⟨d, eq, free⟩
        (ry.unsigned hy (fun h => absent (CheckedSlot.of_child (.right .or_b .here) h))))
  · intro expected sel exclude
    cases truth : bx || by'
    · obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.mp truth
      obtain ⟨i, j, di, dj, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp sel
      exact congrArg₂ Witness.combine (rx.agrees di (fun _ => ⟨ex, fun h =>
        (exclude rfl).2 (CheckedSlot.of_child (.left .or_b .here) h)⟩))
        (ry.agrees dj (fun _ => ⟨ey, fun h => (exclude rfl).2 (CheckedSlot.of_child (.right .or_b .here) h)⟩))
    · rw [truth] at sel
      exact orAgreement run gen reuse policy.strictEnc path dx dy ex ey rx ry truth sel

private theorem orRow {t root args other x y bx by' u v ty m} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.or_b x y) root)
    (typed : HasType .p2wsh (.or_b x y) ty) (mal : HasMalleability .p2wsh (.or_b x y) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.or_b x y) = true)
    (rx : CompetingRow s other x bx u) (ry : CompetingRow s other y by' v) :
    CompetingRow s other (.or_b x y) (bx || by') (Witness.combine u v) := by
  obtain ⟨dx, dy, signed, ex, ey⟩ := orSecurity s.env typed mal nm allowed
  cases truth : bx || by' with
  | false =>
    obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.mp truth
    exact ⟨CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, rx.generated, ry.generated, rfl⟩, by simp⟩
  | true =>
    by_cases hit : CheckedSlot s other (.or_b x y)
    · obtain ⟨sig, seen, key, hk, ck⟩ := hit
      have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes s.context.sigHash).mp
        (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true ck)
      obtain ⟨c, eq, use, _⟩ := signature_discloses_child_satisfaction run gen reuse policy.strictEnc path seen hk
        (P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok ck) valid
      have sel : satisfy (.or_b x y) s.env = some c.witness := by
        simp only [satisfy, eq, CandidateResult.usableWitness?, use]
      exact ⟨orAgreement run gen reuse policy.strictEnc path dx dy ex ey rx.agreement ry.agreement truth sel ▸ sel, fun _ _ => ⟨sig, seen, key, hk, ck⟩⟩
    · have ax : ¬ CheckedSlot s other x := by
        rintro ⟨sig, mem, key, hk, ck⟩
        exact hit ⟨sig, mem, key, List.mem_append_left _ hk, ck⟩
      have ay : ¬ CheckedSlot s other y := by
        rintro ⟨sig, mem, key, hk, ck⟩
        exact hit ⟨sig, mem, key, List.mem_append_right _ hk, ck⟩
      obtain ⟨nx, ex, fx, _⟩ := dx
      obtain ⟨ny, ey, fy, _⟩ := dy
      have leftD : RawUnsigned (satisfactionCandidates x s.env).dsat := ⟨nx, ex, fx⟩
      have rightD : RawUnsigned (satisfactionCandidates y s.env).dsat := ⟨ny, ey, fy⟩
      rcases signed with sx | sy
      · have off : bx = false := by
          cases bx
          · rfl
          · exact (signed_excludes_unsigned sx (rx.agreement.unsigned rfl ax)).elim
        subst bx
        obtain rfl : by' = true := by simpa using truth
        have raw := ry.agreement.unsigned rfl ay
        have eq := or_b_select_right (dy := (satisfactionCandidates y s.env).dsat) leftD raw sx
        have chosen : (satisfactionCandidates (.or_b x y) s.env).sat = _ := eq
        have flag := unsignedSat_iff_rawUnsigned.mpr (chosen ▸ unsigned_combine leftD raw)
        refine ⟨?_, fun _ off => False.elim (Bool.noConfusion (flag.symm.trans off))⟩
        rw [generatedRow, if_pos rfl, satisfy, chosen]
        exact CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, rx.generated, ry.generated, rfl⟩
      · have off : by' = false := by
          cases by'
          · rfl
          · exact (signed_excludes_unsigned sy (ry.agreement.unsigned rfl ay)).elim
        subst by'
        obtain rfl : bx = true := by simpa using truth
        have raw := rx.agreement.unsigned rfl ax
        have eq := or_b_select_left (dx := (satisfactionCandidates x s.env).dsat) raw rightD sy
        have chosen : (satisfactionCandidates (.or_b x y) s.env).sat = _ := eq
        have flag := unsignedSat_iff_rawUnsigned.mpr (chosen ▸ unsigned_combine raw rightD)
        refine ⟨?_, fun _ off => False.elim (Bool.noConfusion (flag.symm.trans off))⟩
        rw [generatedRow, if_pos rfl, satisfy, chosen]
        exact CandidateResult.combine_usableWitness_iff.mpr ⟨u, v, rx.generated, ry.generated, rfl⟩

private theorem evalBoolOr (o : CryptoOracle) (flags : ScriptFlags) (ctx : TxContext) (order : BaseWOutputOrder)
    (a b : Bool) (rest alt : Stack) :
    evaluate o [.op .OP_BOOLOR] (order.outputs (boolToElement a) (boolToElement b) ++ rest) alt flags ctx =
      .success (boolToElement (a || b) :: rest) alt := by
  have dec (v : Bool) : decodeScriptNum (boolToElement v) flags.minimalData maxArithmeticScriptNumBytes = .ok (v.toNat : Int) :=
    (show boolToElement v = scriptNat v.toNat by cases v <;> rfl) ▸
      decodeScriptNum_scriptNat_of_lt (by cases v <;> decide) _
  cases order <;> simp [BaseWOutputOrder.outputs, evaluate, decodeBinaryScriptNums, dec, bind, Except.bind, pure, Except.pure] <;>
    cases a <;> cases b <;> rfl

/-- BOOLOR runs both operands. Under the parent disclosure and selection
rules their observed rows identify the generated satisfaction or the pair
of dissatisfactions, in either W stack order. -/
theorem ObservesB.orB {t root args other x y ty m} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.or_b x y) root)
    (typed : HasType .p2wsh (.or_b x y) ty) (mal : HasMalleability .p2wsh (.or_b x y) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.or_b x y) = true)
    (left : ObservesB s other x) (right : ObservesW s other y) : ObservesB s other (.or_b x y) := by
  intro xs alt out bs seen ok
  obtain ⟨mid, aux, both, last⟩ := evaluate_append_success
    ((compileConcrete_balancedControlFlow x).append (compileConcrete_balancedControlFlow y)) ok
  obtain ⟨stack, savedAlt, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) both
  obtain ⟨a, u, tail, input, rfl, rfl, rx⟩ := left seen first
  obtain ⟨b, v, rest, order, frame, rfl, rfl, ry⟩ := right (fun z h => seen z (input ▸ List.mem_append_right _ h)) second
  have shape := ExecResult.success.inj ((evalBoolOr _ _ _ order a b rest _).symm.trans last)
  exact ⟨a || b, Witness.combine u v, rest, by simp [input, frame, Witness.combine, List.append_assoc],
    shape.1.symm, shape.2.symm, orRow run gen reuse policy path typed mal nm allowed rx ry⟩

/-- Both operands may contain further Boolean choices. Either W wrapper
can protect the left operand during execution of the right operand. -/
inductive BooleanChoiceProgram : CoreFragment → Prop where
  | short {f} : ShortCircuitProgram f true → BooleanChoiceProgram f
  | orD {x y} : BooleanChoiceProgram x → BooleanChoiceProgram y → BooleanChoiceProgram (.or_d x y)
  | either {x y} (swap : Bool) : BooleanChoiceProgram x → BooleanChoiceProgram y →
      BooleanChoiceProgram (.or_b x (if swap then .s y else .a y))

theorem BooleanChoiceProgram.observes {t root args other f} {s : Spend t root}
    (prog : BooleanChoiceProgram f) (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true) : ObservesB s other f := by
  induction prog with
  | short child => exact child.observes run gen reuse policy mat path allowed
  | orD _ _ ix iy =>
    obtain ⟨_, rootMal, rootNm, _⟩ := run.malleability
    obtain ⟨_, _, typed, mal, nm⟩ := child_static_of_path path s.compiled.typed rootMal rootNm
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact BranchRows.boolean.mp (BranchRows.shortCircuit (keep := true) run gen reuse policy path typed mal nm ax ay
      (ix ((FragmentPath.left .or_d .here).trans path) ax)
      (BranchRows.boolean.mpr (iy ((FragmentPath.right .or_d .here).trans path) ay)))
  | @either x y swap _ _ ix iy =>
    obtain ⟨_, rootMal, rootNm, _⟩ := run.malleability
    obtain ⟨_, _, typed, mal, nm⟩ := child_static_of_path path s.compiled.typed rootMal rootNm
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    apply ObservesB.orB run gen reuse policy path typed mal nm allowed (ix ((FragmentPath.left .or_b .here).trans path) ax)
    cases swap with
    | false => exact (iy ((FragmentPath.right .or_b (.wrapper .a .here)).trans path) ay).alt
    | true =>
      cases typed with
      | or_b _ _ ct _ => exact ObservesB.swap ct ay (iy ((FragmentPath.right .or_b (.wrapper .s .here)).trans path) ay)

/-- Canonical P2SH scriptSig equality for nested BOOLOR choices over
signed and unsigned short-circuit and lock conditions. -/
theorem boolean_choice_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (prog : BooleanChoiceProgram f) : Claim s key .standardCanonicalNonMalleability := by
  apply p2sh_unique_of_competing_recovery s run key
  intro args other gen reuse policy mat
  exact ObservesB.recovers (prog.observes run gen reuse policy mat .here s.compiled.allowed)

end LeanMiniscript.Miniscript.Legacy
