import LeanMiniscript.Extraction.LegacyNumericRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness
open TapscriptRecovery.OrI

/-- A forced dissatisfaction (modifier f) must disclose a checked signature
if the competitor actually executes it. -/
def ForcedRow {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) (bit : Bool) : Prop :=
  bit = false → ∀ {m}, HasMalleability .p2wsh f m → m.f = true → CheckedSlot s other f

structure RowEvidence {t root} (s : Spend t root) (other : Witness) (f : CoreFragment)
    (bit : Bool) (w : Witness) : Prop extends RowAgreement s other f bit w where
  forced : ForcedRow s other f bit

private theorem rawDsat {env : SatEnv} {f : CoreFragment}
    (d : (satisfactionCandidates f env).dsat.Unconditional) : RawUnsigned (satisfactionCandidates f env).dsat := by
  obtain ⟨c, eq, flag, _⟩ := d
  exact ⟨c, eq, flag⟩

theorem RowAgreement.signedHit {t root other f b w} {s : Spend t root} (row : RowAgreement s other f b w)
    (on : b = true) (signed : (satisfactionCandidates f s.env).sat.Signed) : CheckedSlot s other f := by
  by_contra no
  exact signed_excludes_unsigned signed (row.unsigned on no)

private theorem excludesAndorGuard {t root other args x y z expected u v} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.andor x y z) root)
    (dx : (satisfactionCandidates x s.env).dsat.Unconditional)
    (sel : satisfy (.andor x y z) s.env = some expected)
    (dsat : dissatisfy x s.env = some u) (sat : satisfy z s.env = some v) (wire : expected = v ++ u) :
    ¬CheckedSlot s other x := by
  have apart := (List.pairwise_append.mp (path.noDup run.typedKeys)).2.2
  exact excludesDsatSlot run gen reuse policy.strictEnc path (.elseBranch .here) (.condition .here)
    (fun k hx hz => apart k (List.mem_append_left _ hx) k hz rfl) sel sat dsat dx.canonicalWhenUsable
    (fun b h => List.mem_append.mp (wire ▸ h))

/-- On a successful andor the executed arm agrees with the selected one.
A checked arm key identifies it directly. If the arm has no checked key,
the guard's disclosure and the unsigned candidate determine the choice. -/
private theorem andorTrue {t root other args x y z u v expected} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.andor x y z) root)
    (dx : (satisfactionCandidates x s.env).dsat.Unconditional) (ex : Expressive x)
    (bit : Bool) (guard : RowAgreement s other x bit u) (arm : RowAgreement s other (if bit then y else z) true v)
    (sel : satisfy (.andor x y z) s.env = some expected) : Witness.combine u v = expected := by
  have agree (i j) (gi : generatedRow s.env x bit = some i) (gj : satisfy (if bit then y else z) s.env = some j)
      (wire : expected = Witness.combine i j) : Witness.combine u v = expected := by
    rw [wire, guard.agrees gi, arm.agrees gj (by simp)]
    intro off
    subst bit
    exact ⟨ex, excludesAndorGuard run gen reuse policy path dx sel gi gj wire⟩
  by_cases hit : CheckedSlot s other (if bit then y else z)
  · obtain ⟨sig, seen, key, hk, ck⟩ := hit
    obtain ⟨i, j, gi, gj, wire⟩ := checked_andor_arm run gen reuse policy.strictEnc path bit hk seen ck sel
    exact agree i j gi gj wire
  · have raw := arm.unsigned rfl hit
    rcases TapscriptRecovery.VConditions.andor_candidate_rows sel with
      ⟨i, j, wire, si, sj, excludes⟩ | ⟨i, j, wire, di, sj, excludes⟩
    · cases bit with
      | true => exact agree i j si sj wire
      | false => exact (excludes (unsigned_combine (rawDsat dx) raw)).elim
    · cases bit with
      | false => exact agree i j di sj wire
      | true => exact (excludes (unsigned_combine (guard.unsigned rfl
          (excludesAndorGuard run gen reuse policy path dx sel di sj wire)) raw)).elim

/-- Compose either executed andor arm. For an expressive false parent the
true guard/false arm route would disclose a signature from X or Y.
The remaining route recovers X and Z's canonical dissatisfactions. -/
theorem RowEvidence.andor {t root other args x y z u v ty m} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.andor x y z) root)
    (typed : HasType .p2wsh (.andor x y z) ty) (mal : HasMalleability .p2wsh (.andor x y z) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.andor x y z) = true)
    (bit result : Bool) (guard : RowAgreement s other x bit u)
    (arm : RowEvidence s other (if bit then y else z) result v) :
    RowEvidence s other (.andor x y z) result (Witness.combine u v) := by
  cases typed with
  | andor tx _ _ ty tz _ _ =>
    cases mal with
    | andor hx hy hz =>
      rename_i mX mY mZ
      simp only [Bool.and_eq_true] at nm
      obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
      obtain ⟨ax, _⟩ := Bool.and_eq_true_iff.mp axy
      have lx := candidateModifiers_of_arity s.env (candidateArity _ ax) tx hx
      have lz := candidateModifiers_of_arity s.env (candidateArity _ az) tz hz
      have dx := lx.expressiveDsat nm.1.1.1.1 nm.1.2
      have ex : Expressive x := ⟨_, hx, nm.1.2⟩
      have forcedAlt (on : bit = true) (off : result = false) (h : (mX.s || mY.f) = true) :
          CheckedSlot s other (.andor x y z) := by
        subst bit
        rcases Bool.or_eq_true_iff.mp h with signed | forced
        · exact CheckedSlot.of_child (.condition .here) (guard.signedHit rfl (lx.signedSat signed))
        · exact CheckedSlot.of_child (.thenBranch .here) (arm.forced off hy forced)
      constructor
      · constructor
        · rintro rfl signed
          by_contra no
          suffices raw : RawUnsigned (satisfactionCandidates (.andor x y z) s.env).sat by
            rw [unsignedSat_iff_rawUnsigned.mpr raw] at signed
            contradiction
          cases bit with
          | true =>
            exact unsigned_select_left_raw (unsigned_combine (guard.unsigned rfl
              (fun h => no (CheckedSlot.of_child (.condition .here) h))) (arm.unsigned rfl
              (fun h => no (CheckedSlot.of_child (.thenBranch .here) h))))
          | false =>
            exact unsigned_select_right_raw (unsigned_combine (rawDsat dx) (arm.unsigned rfl
              (fun h => no (CheckedSlot.of_child (.elseBranch .here) h))))
        · intro expected sel exclude
          cases result with
          | true => exact andorTrue run gen reuse policy path dx ex bit guard arm.toRowAgreement sel
          | false =>
            obtain ⟨⟨_, hm, e⟩, no⟩ := exclude rfl
            obtain rfl := (HasMalleability.andor hx hy hz).unique hm
            obtain ⟨ez, alt⟩ := Bool.and_eq_true_iff.mp e
            cases bit with
            | true => exact (no (forcedAlt rfl rfl alt)).elim
            | false =>
              have dz := lz.expressiveDsat nm.1.1.2 ez
              have canonical := unsigned_select_left (unsigned_combine (rawDsat dx) (rawDsat dz)) sel
              obtain ⟨i,j,di,dj,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp canonical
              exact congrArg₂ Witness.combine (guard.agrees di (fun _ => ⟨ex, fun h =>
                no (CheckedSlot.of_child (.condition .here) h)⟩))
                (arm.agrees dj (fun _ => ⟨⟨_, hz, ez⟩, fun h => no (CheckedSlot.of_child (.elseBranch .here) h)⟩))
      · intro off m' hm forced
        obtain rfl := (HasMalleability.andor hx hy hz).unique hm
        obtain ⟨fz, h⟩ := Bool.and_eq_true_iff.mp forced
        cases bit with
        | true => exact forcedAlt rfl off h
        | false => exact CheckedSlot.of_child (.elseBranch .here) (arm.forced off hz fz)

/-- For K, the final CHECKSIG consumes the selected key and the pending
signature. B and V have no trailing instruction. -/
abbrev branchSuffix (base : BaseType) : Script := if base = .K then [.op .OP_CHECKSIG] else []

abbrev branchValue (base : BaseType) (value : StackElement) : Bool :=
  if base = .V then true else castToBool value

/-- The consumed witness and untouched suffix of an arbitrary competing
execution. A V child has a single successful row and no stack output. -/
def BranchEvidence {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) (base : BaseType) : Prop :=
  ∀ ⦃xs alt out bs⦄, (∀ b ∈ xs, b ∈ other) →
    evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f ++ branchSuffix base)
      xs alt s.flags.script s.context = .success out bs →
    ∃ w : Witness, ∃ rest value, xs = w.toInitialStack ++ rest ∧
      out = (if base = .V then rest else value :: rest) ∧ bs = alt ∧
      RowEvidence s other f (branchValue base value) w

theorem BranchEvidence.classifies {t root f other} {s : Spend t root} (child : BranchEvidence s other f .B) :
    ClassifiesB s other f := by
  intro w rest alt value seen ok
  obtain ⟨v, tail, top, eq, shape, _, row⟩ := child seen (by simpa [branchSuffix] using ok)
  obtain ⟨rfl,rfl⟩ := List.cons.inj shape
  have same : w = v := by simpa [Witness.toInitialStack] using congrArg List.reverse (List.append_cancel_right eq)
  exact same ▸ row.toRowAgreement

theorem BranchEvidence.of_classifies {t root f other m} {s : Spend t root}
    (typed : HasType .p2wsh f ⟨.B,m⟩) (allowed : fragmentAllowed f = true)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (rows : ClassifiesB s other f)
    (forced : ∀ ⦃w : Witness⦄ ⦃rest alt value⦄, (∀ b ∈ w.toInitialStack ++ rest, b ∈ other) →
      evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) (w.toInitialStack ++ rest) alt
        s.flags.script s.context = .success (value :: rest) alt → ForcedRow s other f (castToBool value)) :
    BranchEvidence s other f .B := by
  intro xs alt out bs seen ok
  simp only [branchSuffix, reduceCtorEq, ↓reduceIte, List.append_nil] at ok
  obtain ⟨w, rest, value, rfl, rfl, rfl⟩ := evaluate_b_frame typed allowed policy.nullDummy policy.nullFail
    (fun b h => mat.bound b (seen b h)) ok
  exact ⟨w, rest, value, rfl, rfl, rfl, ⟨rows seen ok, forced seen ok⟩⟩

/-- A concrete andor run splits at the guard, then executes the selected
B, V or K arm. In the K case the same trailing CHECKSIG runs on that arm. -/
theorem BranchEvidence.andor {t root x y z ty m args other} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other) (path : FragmentPath (.andor x y z) root)
    (typed : HasType .p2wsh (.andor x y z) ty) (mal : HasMalleability .p2wsh (.andor x y z) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.andor x y z) = true)
    (guard : ClassifiesB s other x) (yes : BranchEvidence s other y ty.base) (no : BranchEvidence s other z ty.base) :
    BranchEvidence s other (.andor x y z) ty.base := by
  intro xs alt out bs seen ok
  obtain ⟨_, _, body, final⟩ := evaluate_append_success (compileConcrete_balancedControlFlow _) ok
  have parent := typed
  cases typed with
  | @andor _ _ _ _ tyY _ tx _ unit ty tz _ _ =>
    obtain ⟨raw, mid, b, rfl, step, chosen⟩ := evaluate_andor_children tx unit
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1 policy.nullDummy policy.nullFail
      (fun item h => mat.bound item (seen item h)) body
    have input : Witness.toInitialStack raw.reverse = raw := by simp [Witness.toInitialStack]
    have rx : RowAgreement s other x b raw.reverse := by
      simpa using guard (w := raw.reverse) (rest := mid) (alt := alt) (value := boolToElement b) (by simpa [input] using seen) (by simpa [input] using step)
    have get : BranchEvidence s other (if b then y else z) tyY.base := by cases b <;> assumption
    have joined := evaluate_balanced_append (s.oracles .base s.compiled.bytes) s.flags.script s.context
      (compileConcrete_balancedControlFlow (if b then y else z)) (branchSuffix tyY.base) mid alt
    change evaluate _ (compileConcrete (if b then y else z)) mid alt _ _ = _ at chosen
    rw [chosen] at joined
    obtain ⟨v, tail, value, eq, shape, rfl, row⟩ := get (fun item h => seen item (List.mem_append_right _ h)) (joined.trans final)
    exact ⟨Witness.combine raw.reverse v, tail, value, by simp [eq, Witness.combine, Witness.toInitialStack, List.append_assoc],
      shape, rfl, RowEvidence.andor run gen reuse policy path parent mal nm allowed b _ rx row⟩

/-- Clean-stack acceptance supplies the true root result and the empty
suffix. Agreement recovers the complete, separately framed competitor. -/
theorem p2sh_unique_of_classifies {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (recover : ∀ {args other}, satisfyFinal f s.env = some args → Reuse s args other →
      StandardCanonical s other → CompetingMaterial s other → ClassifiesB s other f) :
    Claim s key .standardCanonicalNonMalleability := by
  intro args other _ framed _ policy gen reuse accepted
  obtain ⟨top, bs, ok, truth⟩ := p2sh_competing_evaluate s key framed (run.p2sh rfl) policy run.locktime.1 run.locktime.2 accepted
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack ok
  have row := recover gen reuse policy (CompetingMaterial.of_reuse run gen reuse policy.strictEnc framed)
    (w := other) (rest := []) (alt := []) (value := top) (by simp [Witness.toInitialStack])
    (by simpa [Witness.toInitialStack] using ok)
  rw [truth] at row
  exact congrArg s.scriptSig (row.agrees (satisfyFinal_some_satisfy gen) (by simp))

end LeanMiniscript.Miniscript.Legacy
