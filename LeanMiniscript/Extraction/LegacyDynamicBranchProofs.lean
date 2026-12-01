import LeanMiniscript.Extraction.LegacyGeneratedBranchProofs
import LeanMiniscript.Extraction.LegacyMultiObligationProofs
import LeanMiniscript.Properties.ResourcePathBoundsProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

abbrev projectedDynamicOps (f : CoreFragment) (sat : Bool) :=
  if sat then (opPathBounds f).sat else (opPathBounds f).dsat

/-- A generated B or V row pays the static cost plus the keys of the active
multisig checks. Its projected compiler path bounds this extra charge. -/
def DynamicRows {t root} (s : Spend t root) (f : CoreFragment) (returns : Bool) : Prop :=
  ∀ sat : Bool, ∀ w, generatedRow s.env f sat = some w →
    ∃ extra, dynamicChargeBound (projectedDynamicOps f sat) extra ∧
      let ops := staticOpCount f + extra
      w.length ≤ ops ∧ BaseFrame s (compileConcrete f) w.reverse (branchOutput returns sat) ops (3 * ops + 1)

private theorem multiCost (k : Nat) (keys : List PubKey) (verify : Bool) :
    staticOpCount (if verify then .v (.multi k keys) else .multi k keys) = 1 := by
  have pushes : nonPushOpCount (compileKeyPushes keys) = 0 := by
    induction keys with
    | nil => rfl
    | cons key ks ih => simpa [compileKeyPushes, nonPushOpCount_cons, isNonPushElement] using ih
  let pre := [.pushNum k] ++ compileKeyPushes keys ++ [.pushNum keys.length]
  have code : compileConcrete (.multi k keys) = pre ++ [.op .OP_CHECKMULTISIG] := by
    simp [compileConcrete, compileWithKeyHash, pre, List.append_assoc]
  have count : nonPushOpCount pre = 0 := by
    simp only [pre, nonPushOpCount_append, pushes]
    rfl
  cases verify with
  | false => change nonPushOpCount (compileConcrete (.multi k keys)) = 1; rw [code, nonPushOpCount_append, count]; rfl
  | true =>
    change nonPushOpCount (compileVerify (compileConcrete (.multi k keys))) = 1
    rw [code, compileVerify_append_singleton]
    change nonPushOpCount (pre ++ [.op .OP_CHECKMULTISIGVERIFY]) = 1
    rw [nonPushOpCount_append, count]
    rfl

theorem DynamicRows.multi {t root k keys} (s : Spend t root) (run : Run s)
    (allowed : fragmentAllowed (.multi k keys) = true) (member : ∀ j ∈ keys, j ∈ root.keys)
    (verify : Bool) : DynamicRows s (if verify then .v (.multi k keys) else .multi k keys) (!verify) := by
  intro sat w gen
  have verified : verify = true → sat = true := by
    cases verify <;> cases sat <;> simp_all [generatedRow, dissatisfy, satisfactionCandidates, CandidateResult.usableWitness?]
  have row : generatedRow s.env (.multi k keys) sat = some w := by
    cases verify <;> cases sat <;> first | exact gen | contradiction
  obtain ⟨len, frame⟩ := generated_multi_frame s run allowed member sat verify verified row
  refine ⟨keys.length, ⟨keys.length, ?_, Nat.le_refl _⟩, ?_⟩
  · cases verify <;> cases sat <;> first | rfl | contradiction
  · dsimp only
    rw [multiCost]
    have h := allowed
    simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by omega, ?_⟩
    cases verify <;> exact frame.weakenPeak (by omega)

theorem DynamicRows.pk {t root} (s : Spend t root) (run : Run s) (k : PubKey)
    (member : k ∈ root.keys) (allowed : fragmentAllowed (.c (.pk_k k)) = true) (verify : Bool) :
    DynamicRows s (if verify then .v (.c (.pk_k k)) else .c (.pk_k k)) (!verify) := by
  intro sat w gen
  have verified : verify = true → sat = true := by
    cases verify <;> cases sat <;> simp_all [generatedRow, dissatisfy, satisfactionCandidates, CandidateResult.usableWitness?]
  have row : generatedRow s.env (.c (.pk_k k)) sat = some w := by
    cases verify <;> cases sat <;> first | exact gen | contradiction
  obtain ⟨sig, rfl, sel⟩ : ∃ sig, w = [sig] ∧
      (if sat then s.env.signatureFor k = some sig else sig = falseElement) := by
    cases sat <;> cases h : s.env.signatureFor k <;> simp_all [generatedRow, List.singleton]
  have exec := BaseFrame.pk s run k member allowed sig sat sel verify verified
  refine ⟨0, ⟨0, ?_, Nat.le_refl _⟩, ?_⟩
  · cases verify <;> cases sat <;> first | rfl | contradiction
  · cases verify <;> exact ⟨Nat.le_refl 1, exec.weakenPeak (by decide : 2 ≤ 4)⟩

theorem DynamicRows.andV {t root x y r} {s : Spend t root} (left : DynamicRows s x false)
    (right : DynamicRows s y r) : DynamicRows s (.and_v x y) r := by
  intro sat w gen
  have rows : ∃ u v, satisfy x s.env = some u ∧ generatedRow s.env y sat = some v ∧ w = Witness.combine u v := by
    cases sat
    · exact CandidateResult.combine_usableWitness_iff.mp (CandidateResult.markNonCanonical_usableWitness_iff.mp gen)
    · exact CandidateResult.combine_usableWitness_iff.mp gen
  obtain ⟨u, v, hu, hv, rfl⟩ := rows
  obtain ⟨dx, bx, lu, hx⟩ := left true u hu
  obtain ⟨dy, by', lv, hy⟩ := right sat v hv
  refine ⟨dx + dy, ?_, ?_⟩
  · cases sat <;> exact dynamicChargeBound_sequential bx by'
  · dsimp only
    rw [show staticOpCount (.and_v x y) = staticOpCount x + staticOpCount y from nonPushOpCount_append _ _]
    have eq : staticOpCount x + staticOpCount y + (dx + dy) = (staticOpCount x + dx) + (staticOpCount y + dy) := by omega
    rw [eq]
    simp only [Witness.combine, List.length_append, List.reverse_append]
    exact ⟨by omega, (hx.andV hy).weakenPeak (by simp; omega)⟩

theorem DynamicRows.shortCircuit {t root x y} {s : Spend t root} (keep : Bool)
    (members : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root)
    (left : DynamicRows s x true) (right : DynamicRows s y keep) : DynamicRows s (shortCircuitFragment keep x y) keep := by
  intro sat w gen
  rcases shortCircuitRows keep sat gen with ⟨rfl, h⟩ | ⟨u, v, hu, hv, rfl⟩
  · obtain ⟨d, bound, len, exec⟩ := left true w h
    refine ⟨d, ?_, ?_⟩
    · cases keep <;> exact dynamicChargeBound_choiceLeft bound
    · dsimp only
      rw [shortCircuitCount]
      have step := BaseFrame.shortLeft keep members (by rfl) exec
      have cost : staticOpCount x + d + (if keep then 2 else 1) + staticOpCount y + 1 =
          staticOpCount x + (if keep then 2 else 1) + staticOpCount y + 1 + d := by omega
      rw [cost] at step
      refine ⟨by omega, step.weakenPeak ?_⟩
      cases keep <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · obtain ⟨dx, bx, lu, hx⟩ := left false u hu
    obtain ⟨dy, by', lv, hy⟩ := right sat v hv
    refine ⟨dx + dy, ?_, ?_⟩
    · cases keep <;> cases sat
      · contradiction
      · exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
      · exact dynamicChargeBound_sequential bx by'
      · exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
    · dsimp only
      rw [shortCircuitCount]
      have h := BaseFrame.shortRight keep (by rfl) hx hy
      simp only [Witness.combine, List.reverse_append, List.length_append, List.length_reverse] at *
      have len : (branchOutput keep sat).length ≤ 1 := by cases keep <;> simp [branchOutput]
      let ops := staticOpCount x + (if keep then 2 else 1) + staticOpCount y + 1 + (dx + dy)
      have cost : staticOpCount x + dx + (if keep then 2 else 1) + (staticOpCount y + dy) + 1 = ops := by dsimp [ops]; omega
      rw [cost] at h
      refine ⟨by omega, h.weakenPeak ?_⟩
      cases keep <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

theorem DynamicRows.andor {t root x y z r} {s : Spend t root}
    (members : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (guard : DynamicRows s x true) (left : DynamicRows s y r) (right : DynamicRows s z r) :
    DynamicRows s (.andor x y z) r := by
  intro sat w gen
  obtain ⟨bit, u, v, hu, hv, rfl⟩ := andorRows sat gen
  have child : DynamicRows s (if bit then y else z) r := by cases bit <;> assumption
  obtain ⟨dx, bx, lu, hx⟩ := guard bit u hu
  obtain ⟨dy, by', lv, hy⟩ := child sat v hv
  have truth : castToBool (boolToElement bit) = bit := by cases bit <;> rfl
  have step := BaseFrame.andor bit members truth hx hy
  refine ⟨dx + dy, ?_, ?_⟩
  · cases bit <;> cases sat <;>
      first | exact dynamicChargeBound_choiceLeft (dynamicChargeBound_sequential bx by')
            | exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
  · dsimp only
    rw [andorCount]
    have len : (branchOutput r sat).length ≤ 1 := by cases r <;> simp [branchOutput]
    simp only [Witness.combine, List.reverse_append, List.length_append, List.length_reverse] at *
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
      refine ⟨by omega, ?_⟩
    all_goals
      convert step.weakenPeak (q := 3 * (staticOpCount x + staticOpCount y + staticOpCount z + 3 + (dx + dy)) + 1)
        (by omega) using 1
      dsimp only [staticOpCount]
      omega

/-- Both compiler projections cover their generated rows. Framing checks
the scriptSig pushes, and the compiled target supplies the redeem size. -/
theorem DynamicRows.verdict {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (rows : DynamicRows s f true) (sat : Bool) {w} (fr : s.Framed w) (gen : generatedRow s.env f sat = some w) :
    s.verdict key w = if sat then .ok () else .error (.script .evalFalse) := by
  obtain ⟨extra, ⟨limit, hit, le⟩, _, frame⟩ := rows sat w gen
  have bound : staticOpCount f + extra ≤ 201 := by
    change nonPushOpCount (compileConcrete f) + extra ≤ 201
    rw [nonPushOpCount_compileConcrete, nonPushOpCount_compileForResourceAnalysis]
    cases sat with
    | true =>
      obtain ⟨lim, pathEq, fits⟩ := consensus_satisfaction_op_bound s.compiled
      change (opPathBounds f).sat = some limit at hit
      obtain rfl := Option.some.inj (pathEq.symm.trans hit)
      omega
    | false =>
      have fits := run.dissatisfactionOps
      change (opPathBounds f).dsat = some limit at hit
      simp only [dissatisfactionOpsWithinLimit, hit, decide_eq_true_eq] at fits
      change nonPushOpCount (compileForResourceAnalysis f) + limit ≤ 201 at fits
      omega
  let st : RuntimeState := {stack := [], altStack := [], weight := 0}
  have h := frame st rfl (by dsimp [st]; omega) (by simpa [st] using bound)
  rw [compiled_segment_verdict s key w fr run.p2sh, ← TransactionOracleTrace.family_eq_spec]
  simp only [st, Spend.oracles, List.append_nil, Nat.zero_add] at h
  rw [h]
  cases sat <;> simp [branchOutput, finishSegment, stackVerdict, requireTruthy, Except.bind, bind]
  rfl

/-- Nested BASE branches whose B and V leaves may use CHECKSIG or
CHECKMULTISIG. Each node keeps the enclosing spend's signing script. -/
inductive SignatureBranch : CoreFragment → Bool → Prop where
  | pk (k : PubKey) : SignatureBranch (.c (.pk_k k)) true
  | verifyPk (k : PubKey) : SignatureBranch (.v (.c (.pk_k k))) false
  | multi (k : Nat) (keys : List PubKey) : SignatureBranch (.multi k keys) true
  | verifyMulti (k : Nat) (keys : List PubKey) : SignatureBranch (.v (.multi k keys)) false
  | andV {x y r} : SignatureBranch x false → SignatureBranch y r → SignatureBranch (.and_v x y) r
  | orC {x y} : SignatureBranch x true → SignatureBranch y false → SignatureBranch (.or_c x y) false
  | orD {x y} : SignatureBranch x true → SignatureBranch y true → SignatureBranch (.or_d x y) true
  | andor {x y z r} : SignatureBranch x true → SignatureBranch y r → SignatureBranch z r →
      SignatureBranch (.andor x y z) r

theorem signatureBranch_rows {t root f r} (s : Spend t root) (run : Run s) (tree : SignatureBranch f r)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (member : ∀ e ∈ compileConcrete f, e ∈ compileConcrete root) : DynamicRows s f r := by
  induction tree with
  | pk k => exact DynamicRows.pk s run k (keys k (.head _)) allowed false
  | verifyPk k => exact DynamicRows.pk s run k (keys k (.head _)) allowed true
  | multi k ks => exact DynamicRows.multi s run allowed keys false
  | verifyMulti k ks => exact DynamicRows.multi s run allowed keys true
  | andV _ _ lx rx | orC _ _ lx rx | orD _ _ lx rx =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    first | apply DynamicRows.andV | apply DynamicRows.shortCircuit false | apply DynamicRows.shortCircuit true
    all_goals first | apply lx ax | apply rx ay | skip
    all_goals intro item mem
    all_goals first
      | apply keys item; simp [CoreFragment.keys, mem]
      | apply member item; simp only [compileConcrete] at mem; simp [compileConcrete, compileWithKeyHash, mem]
  | andor _ _ _ guard left right =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    apply DynamicRows.andor member
    all_goals first | apply guard ax | apply left ay | apply right az
    all_goals intro item mem
    all_goals first
      | apply keys item; simp [CoreFragment.keys, mem]
      | apply member item; simp only [compileConcrete] at mem; simp [compileConcrete, compileWithKeyHash, mem]

theorem signatureBranch_claims {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : SignatureBranch f true) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  have rows := signatureBranch_rows s run tree s.compiled.allowed (fun _ h => h) (fun _ h => h)
  have verdict := DynamicRows.verdict s run key rows
  refine ⟨fun _ fr gen => verdict true fr (satisfyFinal_some_satisfy gen), fun _ fr gen => verdict false fr gen, ?_⟩
  intro args fr generated e failed
  rcases generated with gen | gen
  · rw [verdict true fr gen] at failed
    contradiction
  · rw [verdict false fr gen] at failed
    cases failed
    rfl

end LeanMiniscript.Miniscript.Legacy
