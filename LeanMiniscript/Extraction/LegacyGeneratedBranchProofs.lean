import LeanMiniscript.Extraction.LegacyGeneratedThresholdProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

abbrev generatedRow (env : SatEnv) (f : CoreFragment) (sat : Bool) :=
  if sat then satisfy f env else dissatisfy f env
abbrev branchOutput (returns sat : Bool) : Stack := if returns then [boolToElement sat] else []

private theorem resultLength (returns sat : Bool) : (branchOutput returns sat).length ≤ 1 := by
  cases returns <;> simp [branchOutput]

theorem andorCount (x y z : CoreFragment) :
    staticOpCount (.andor x y z) = staticOpCount x + staticOpCount y + staticOpCount z + 3 := by
  change nonPushOpCount (compileConcrete x ++ [.op .OP_NOTIF] ++ compileConcrete z ++ [.op .OP_ELSE] ++
    compileConcrete y ++ [.op .OP_ENDIF]) = _
  simp only [nonPushOpCount_append]
  change staticOpCount x + 1 + staticOpCount z + 1 + staticOpCount y + 1 = _
  omega

def shortCircuitFragment (keep : Bool) (x y : CoreFragment) : CoreFragment := if keep then .or_d x y else .or_c x y

theorem shortCircuitCount (keep : Bool) (x y : CoreFragment) :
    staticOpCount (shortCircuitFragment keep x y) = staticOpCount x + (if keep then 2 else 1) + staticOpCount y + 1 := by
  cases keep <;> simp only [staticOpCount, shortCircuitFragment, Bool.false_eq_true, ↓reduceIte, compileConcrete, compileWithKeyHash, nonPushOpCount_append] <;> rfl

theorem StaticRows.andV {t root x y returns} {s : Spend t root}
    (left : StaticRows s x false) (right : StaticRows s y returns) :
    StaticRows s (.and_v x y) returns := by
  intro sat w gen
  have rows : ∃ u v, satisfy x s.env = some u ∧ generatedRow s.env y sat = some v ∧ w = Witness.combine u v := by
    cases sat
    · exact CandidateResult.combine_usableWitness_iff.mp (CandidateResult.markNonCanonical_usableWitness_iff.mp gen)
    · exact CandidateResult.combine_usableWitness_iff.mp gen
  obtain ⟨u, v, hu, hv, rfl⟩ := rows
  obtain ⟨lu, runX⟩ := left true u hu
  obtain ⟨lv, runY⟩ := right sat v hv
  have cost : staticOpCount (.and_v x y) = staticOpCount x + staticOpCount y := nonPushOpCount_append _ _
  change _ ≤ staticOpCount _ ∧ BaseFrame _ _ _ _ (staticOpCount _) (2 * staticOpCount _)
  rw [cost]
  simp only [Witness.combine, List.length_append, List.reverse_append]
  dsimp only [staticOpCount] at *
  refine ⟨by omega, (runX.andV runY).weakenPeak ?_⟩
  simp only [List.length_reverse]
  omega

theorem andorRows {x y z env w} (sat : Bool) (gen : generatedRow env (.andor x y z) sat = some w) :
    ∃ guard u v, generatedRow env x guard = some u ∧ generatedRow env (if guard then y else z) sat = some v ∧
      w = Witness.combine u v := by
  cases sat <;> rcases CandidateResult.select_usableWitness_cases gen with h | h
  · exact ⟨false, CandidateResult.combine_usableWitness_iff.mp h⟩
  · exact ⟨true, CandidateResult.combine_usableWitness_iff.mp (CandidateResult.markNonCanonical_usableWitness_iff.mp h)⟩
  · exact ⟨true, CandidateResult.combine_usableWitness_iff.mp h⟩
  · exact ⟨false, CandidateResult.combine_usableWitness_iff.mp h⟩

theorem StaticRows.andor {t root x y z returns} {s : Spend t root}
    (member : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (guard : StaticRows s x true) (left : StaticRows s y returns) (right : StaticRows s z returns) :
    StaticRows s (.andor x y z) returns := by
  intro sat w gen
  obtain ⟨b, u, v, hu, hv, rfl⟩ := andorRows sat gen
  have selected : StaticRows s (if b then y else z) returns := by cases b <;> assumption
  obtain ⟨lu, runX⟩ := guard b u hu
  obtain ⟨lv, runY⟩ := selected sat v hv
  have truth : castToBool (boolToElement b) = b := by cases b <;> rfl
  have h := BaseFrame.andor b member truth runX runY
  have len := resultLength returns sat
  change _ ≤ staticOpCount _ ∧ BaseFrame _ _ _ (branchOutput returns sat) (staticOpCount _) (2 * staticOpCount _)
  rw [andorCount]
  simp only [Witness.combine, List.length_append, List.reverse_append]
  change BaseFrame _ _ _ (branchOutput returns sat)
    (staticOpCount x + staticOpCount (if b then y else z) + (if b then staticOpCount z else staticOpCount y) + 3) _ at h
  dsimp only [staticOpCount, branchOutput] at *
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_reverse] at * <;>
    refine ⟨by omega, ?_⟩
  · rw [Nat.add_right_comm _ (nonPushOpCount (compileConcrete y))]
    exact h.weakenPeak (by omega)
  · exact h.weakenPeak (by omega)

theorem shortCircuitRows {x y env w} (keep sat : Bool) (gen : generatedRow env (shortCircuitFragment keep x y) sat = some w) :
    (sat = true ∧ satisfy x env = some w) ∨
      ∃ u v, dissatisfy x env = some u ∧ generatedRow env y sat = some v ∧ w = Witness.combine u v := by
  cases keep <;> cases sat
  · contradiction
  · rcases CandidateResult.select_usableWitness_cases gen with h | h
    · exact .inl ⟨rfl, h⟩
    · exact .inr (CandidateResult.combine_usableWitness_iff.mp h)
  · exact .inr (CandidateResult.combine_usableWitness_iff.mp gen)
  · rcases CandidateResult.select_usableWitness_cases gen with h | h
    · exact .inl ⟨rfl, h⟩
    · exact .inr (CandidateResult.combine_usableWitness_iff.mp h)

theorem StaticRows.shortCircuit {t root x y} {s : Spend t root} (keep : Bool)
    (member : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root)
    (left : StaticRows s x true) (right : StaticRows s y keep) :
    StaticRows s (if keep then .or_d x y else .or_c x y) keep := by
  intro sat w gen
  change _ ≤ staticOpCount (shortCircuitFragment keep x y) ∧ BaseFrame _ _ _ (branchOutput keep sat)
    (staticOpCount (shortCircuitFragment keep x y)) (2 * staticOpCount (shortCircuitFragment keep x y))
  rw [shortCircuitCount]
  rcases shortCircuitRows keep sat gen with ⟨rfl, hg⟩ | ⟨u, v, hu, hv, rfl⟩
  · obtain ⟨len, h⟩ := left true w hg
    refine ⟨by omega, (BaseFrame.shortLeft keep member (by rfl) h).weakenPeak ?_⟩
    split <;> omega
  · obtain ⟨lu, hx⟩ := left false u hu
    obtain ⟨lv, hy⟩ := right sat v hv
    have len := resultLength keep sat
    simp only [Witness.combine, List.length_append, List.reverse_append]
    refine ⟨by omega, (BaseFrame.shortRight keep (by rfl) hx hy).weakenPeak ?_⟩
    simp only [List.length_reverse]
    change max (max _ _ + _) (max _ (branchOutput keep sat).length) ≤ _
    cases keep <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- W rows used in mixed key programs. a: accepts any B subtree and
s:pk has one signature slot on both projections. -/
def keyThresholdBody : CoreFragment → Option CoreFragment
  | .a x => some x
  | .s (.c (.pk_k k)) => some (.c (.pk_k k))
  | _ => none

/-- Mutually nested B and V branch programs. Boolean binary nodes save the
left result with a:, and V leaves use the fused CHECKSIGVERIFY instruction. -/
inductive KeyBranchProgram : CoreFragment → Bool → Prop where
  | pk (k : PubKey) : KeyBranchProgram (.c (.pk_k k)) true
  | verifyPk (k : PubKey) : KeyBranchProgram (.v (.c (.pk_k k))) false
  | andV {x y r} : KeyBranchProgram x false → KeyBranchProgram y r → KeyBranchProgram (.and_v x y) r
  | andB {x y} : KeyBranchProgram x true → KeyBranchProgram y true → KeyBranchProgram (.and_b x (.a y)) true
  | orB {x y} : KeyBranchProgram x true → KeyBranchProgram y true → KeyBranchProgram (.or_b x (.a y)) true
  | orC {x y} : KeyBranchProgram x true → KeyBranchProgram y false → KeyBranchProgram (.or_c x y) false
  | orD {x y} : KeyBranchProgram x true → KeyBranchProgram y true → KeyBranchProgram (.or_d x y) true
  | andor {x y z r} : KeyBranchProgram x true → KeyBranchProgram y r → KeyBranchProgram z r →
      KeyBranchProgram (.andor x y z) r
  | thresh {k x xs} (head : KeyBranchProgram x true)
      (wrapped : ∀ w ∈ xs, (keyThresholdBody w).isSome)
      (tail : ∀ w (m : w ∈ xs), KeyBranchProgram ((keyThresholdBody w).get (wrapped w m)) true) :
      KeyBranchProgram (.thresh k (x :: xs)) true

private theorem thresholdChildMem {k xs x child} (m : child ∈ x :: xs) :
    ∀ e ∈ compileConcrete child, e ∈ compileConcrete (.thresh k (x :: xs)) := by
  intro e he
  change e ∈ (compileConcrete x ++ compileThreshTailWithKeyHash concreteKeyHash xs) ++ _
  apply List.mem_append_left
  rcases List.mem_cons.mp m with rfl | hm
  · exact List.mem_append_left _ he
  · apply List.mem_append_right
    clear m
    induction xs with
    | nil => contradiction
    | cons hd tl ih =>
      change e ∈ (compileConcrete hd ++ [.op .OP_ADD]) ++ _
      rcases List.mem_cons.mp hm with rfl | h
      · exact List.mem_append_left _ (List.mem_append_left _ he)
      · exact List.mem_append_right _ (ih h)

private theorem wrappedBody {w child} (h : keyThresholdBody w = some child) :
    w = .a child ∨ ∃ k, child = .c (.pk_k k) ∧ w = .s child := by
  unfold keyThresholdBody at h
  split at h <;> simp_all
  exact ⟨_, h.symm⟩

/-- Every usable generated row in the grammar executes within its parent
spend. The compiler checks and key material are scoped to this child. -/
theorem keyBranchProgram_rows {t root f r} (s : Spend t root) (run : Run s) (p : KeyBranchProgram f r)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (member : ∀ e ∈ compileConcrete f, e ∈ compileConcrete root) : StaticRows s f r := by
  cases p with
  | pk k => exact keyBooleanTree_frame s run (.pk k) allowed keys
  | verifyPk k =>
    intro sat w gen
    cases sat
    · contradiction
    · cases sel : s.env.signatureFor k with
      | none => simp [sel] at gen
      | some sig =>
        obtain rfl : w = [sig] := by simpa [sel, List.singleton, eq_comm] using gen
        exact ⟨Nat.le_refl 1, BaseFrame.pk s run k (keys k (.head _)) allowed sig true sel true (by simp)⟩
  | andV hx hy | andB hx hy | orB hx hy | orC hx hy | orD hx hy =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    first | apply StaticRows.andV | apply StaticRows.boolean s false | apply StaticRows.boolean s true
          | apply StaticRows.shortCircuit false | apply StaticRows.shortCircuit true
    all_goals first
      | apply keyBranchProgram_rows s run hx ax
      | apply keyBranchProgram_rows s run hy ay
      | skip
    all_goals intro item mem
    all_goals first
      | apply keys item; simp [CoreFragment.keys, mem]
      | apply member item; simp only [compileConcrete] at mem; simp [compileConcrete, compileWithKeyHash, mem]
  | andor hx hy hz =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    apply StaticRows.andor member
    all_goals first | apply keyBranchProgram_rows s run hx ax | apply keyBranchProgram_rows s run hy ay | apply keyBranchProgram_rows s run hz az
    all_goals intro item mem
    all_goals first
      | apply keys item; simp [CoreFragment.keys, mem]
      | apply member item; simp only [compileConcrete] at mem; simp [compileConcrete, compileWithKeyHash, mem]

  | @thresh k x xs hx wrapped rest =>
    obtain ⟨ax, axs⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2
    apply StaticRows.threshold allowed
    · exact keyBranchProgram_rows s run hx ax
        (fun key mem => keys key (List.mem_append_left _ mem))
        (fun e mem => member e (thresholdChildMem (.head _) e mem))
    · intro w m
      have prog := rest w m
      generalize eq : (keyThresholdBody w).get (wrapped w m) = child at prog
      have body := Option.eq_some_iff_get_eq.mpr ⟨wrapped w m, eq⟩
      have aw := permittedMember axs w m
      have km := TapscriptWitness.threshold_keys_member (List.mem_cons_of_mem x m)
      have em := thresholdChildMem (k := k) (List.mem_cons_of_mem x m)
      rcases wrappedBody body with rfl | ⟨j, rfl, rfl⟩
      · apply StaticWRows.alt
        exact keyBranchProgram_rows s run prog aw (fun key h => keys key (km key h))
          (fun e h => member e (em e (by simp only [compileConcrete] at h; simp [compileConcrete, compileWithKeyHash, h])))
      · apply StaticWRows.swap (keyBooleanTree_frame s run (.pk j) aw (fun key h => keys key (km key h)))
        intro sat w gen
        cases sat <;> cases sel : s.env.signatureFor j <;> simp_all [List.singleton] <;> subst w <;> rfl
termination_by sizeOf f
decreasing_by
  all_goals subst_vars
  all_goals try have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  all_goals simp_wf
  all_goals first | omega | (simp at small; omega)

/-- At a B root the compiler's static opcode limit supplies both runtime
budgets. The generated stack contains exactly the chosen truth value. -/
theorem StaticRows.verdict {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (rows : StaticRows s f true) (sat : Bool) {args} (fr : s.Framed args)
    (gen : (if sat then satisfy f s.env else dissatisfy f s.env) = some args) :
    s.verdict key args = if sat then .ok () else .error (.script .evalFalse) := by
  obtain ⟨_, exec⟩ := rows sat args gen
  obtain ⟨_, _, limit⟩ := consensus_satisfaction_op_bound s.compiled
  rw [← nonPushOpCount_compileForResourceAnalysis, ← nonPushOpCount_compileConcrete] at limit
  let st : RuntimeState := {stack := [], altStack := [], weight := 0}
  have bound : staticOpCount f ≤ 201 := by unfold staticOpCount; omega
  have h := exec st rfl (by change 0 + 0 + 2 * staticOpCount f ≤ 1000; omega) (by simpa [st] using bound)
  rw [compiled_segment_verdict s key args fr run.p2sh, ← TransactionOracleTrace.family_eq_spec]
  simp only [st, Spend.oracles, List.append_nil, Nat.zero_add] at h
  rw [h]
  cases sat <;> simp [finishSegment, Except.bind, stackVerdict, requireTruthy, bind]
  rfl

theorem keyBranchProgram_claims {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : KeyBranchProgram f true) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  have rows := keyBranchProgram_rows s run tree s.compiled.allowed (fun _ h => h) (fun _ h => h)
  have verdict := StaticRows.verdict s run key rows
  refine ⟨fun _ fr gen => verdict true fr (satisfyFinal_some_satisfy gen), fun _ fr gen => verdict false fr gen, ?_⟩
  intro args fr generated e failed
  rcases generated with gen | gen
  · rw [verdict true fr gen] at failed
    contradiction
  · rw [verdict false fr gen] at failed
    cases failed
    rfl

end LeanMiniscript.Miniscript.Legacy
