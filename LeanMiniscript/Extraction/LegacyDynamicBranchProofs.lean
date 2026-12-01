import LeanMiniscript.Extraction.LegacyGeneratedArityProofs
import LeanMiniscript.Extraction.LegacyAtomicFrameProofs
import LeanMiniscript.Extraction.LegacyMultiObligationProofs
import LeanMiniscript.Properties.ResourcePathBoundsProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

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

theorem DynamicRows.andV {framed : Bool} {t root x y r} {s : Spend t root} (left : DynamicRows s x false framed)
    (right : DynamicRows s y r framed) : DynamicRows s (.and_v x y) r framed := by
  intro sat w gen
  obtain ⟨u, v, hu, hv, rfl⟩ := andVRows sat gen.generated
  obtain ⟨dx, bx, lu, hx⟩ := left true u (gen.first hu)
  obtain ⟨dy, by', lv, hy⟩ := right sat v (gen.second hv)
  refine ⟨dx + dy, ?_, ?_⟩
  · cases sat <;> exact dynamicChargeBound_sequential bx by'
  · dsimp only
    rw [show staticOpCount (.and_v x y) = staticOpCount x + staticOpCount y from nonPushOpCount_append _ _]
    have eq : staticOpCount x + staticOpCount y + (dx + dy) = (staticOpCount x + dx) + (staticOpCount y + dy) := by omega
    rw [eq]
    simp only [Witness.combine, List.length_append, List.reverse_append]
    exact ⟨by omega, (hx.andV hy).weakenPeak (by simp; omega)⟩

theorem DynamicRows.shortCircuit {framed : Bool} {t root x y} {s : Spend t root} (keep : Bool)
    (members : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root)
    (left : DynamicRows s x true framed) (right : DynamicRows s y keep framed) : DynamicRows s (shortCircuitFragment keep x y) keep framed := by
  intro sat w gen
  rcases shortCircuitRows keep sat gen.generated with ⟨rfl, h⟩ | ⟨u, v, hu, hv, rfl⟩
  · obtain ⟨d, bound, len, exec⟩ := left true w (gen.reuse h)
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
  · obtain ⟨dx, bx, lu, hx⟩ := left false u (gen.first hu)
    obtain ⟨dy, by', lv, hy⟩ := right sat v (gen.second hv)
    refine ⟨dx + dy, ?_, ?_⟩
    · have raw := gen.generated
      cases keep <;> cases sat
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

theorem DynamicRows.andor {framed : Bool} {t root x y z r} {s : Spend t root}
    (members : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (guard : DynamicRows s x true framed) (left : DynamicRows s y r framed) (right : DynamicRows s z r framed) :
    DynamicRows s (.andor x y z) r framed := by
  intro sat w gen
  obtain ⟨bit, u, v, hu, hv, rfl⟩ := andorRows sat gen.generated
  have child : DynamicRows s (if bit then y else z) r framed := by cases bit <;> assumption
  obtain ⟨dx, bx, lu, hx⟩ := guard bit u (gen.first hu)
  obtain ⟨dy, by', lv, hy⟩ := child sat v (gen.second hv)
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
theorem generated_frame_verdict {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (sat : Bool) {w top extra} (fr : s.Framed w) (truth : castToBool top = sat)
    (charge : dynamicChargeBound (projectedDynamicOps f sat) extra)
    (frame : BaseFrame s (compileConcrete f) w.reverse [top] (staticOpCount f + extra)
      (3 * (staticOpCount f + extra) + 1)) :
    s.verdict key w = if sat then .ok () else .error (.script .evalFalse) := by
  obtain ⟨limit, hit, le⟩ := charge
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
  cases sat <;> simp [finishSegment, stackVerdict, requireTruthy, truth, Except.bind, bind,
    pure, Except.pure]

theorem DynamicRows.verdict {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (rows : DynamicRows s f true) (sat : Bool) {w} (fr : s.Framed w) (gen : generatedRow s.env f sat = some w) :
    s.verdict key w = if sat then .ok () else .error (.script .evalFalse) := by
  obtain ⟨_, charge, _, frame⟩ := rows sat w gen
  exact generated_frame_verdict s run key sat fr (show castToBool (boolToElement sat) = sat by cases sat <;> rfl) charge frame

theorem DynamicRows.boolean {t root x y} {s : Spend t root} (either : Bool)
    (left : DynamicRows s x true) (right : DynamicWRows s y) :
    DynamicRows s (if either then .or_b x y else .and_b x y) true := by
  intro sat w gen
  obtain ⟨a, b, u, v, hu, hv, bits, rfl⟩ := booleanRows either sat gen
  obtain ⟨dx, bx, lu, hx⟩ := left a u hu
  obtain ⟨dy, by', lv, child⟩ := right b v hv
  obtain ⟨order, hy⟩ := child (boolToElement a)
  have op := BaseFrame.booleanOp s order either sat a b bits
  have finish := ((hx.suffix v.reverse).append hy).append op
  refine ⟨dx + dy, ?_, ?_⟩
  · cases either <;> cases sat <;> cases a <;> cases b <;> simp [BooleanSelection] at bits
    all_goals first
      | exact dynamicChargeBound_sequential bx by'
      | exact dynamicChargeBound_choiceLeft (dynamicChargeBound_sequential bx by')
      | exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
  · have code : compileConcrete (if either then .or_b x y else .and_b x y) =
        (compileConcrete x ++ compileConcrete y) ++ [.op (if either then .OP_BOOLOR else .OP_BOOLAND)] := by
      cases either <;> rfl
    have cost : staticOpCount (if either then .or_b x y else .and_b x y) + (dx + dy) =
        (staticOpCount x + dx + (staticOpCount y + dy)) + 1 := by
      unfold staticOpCount
      rw [code, nonPushOpCount_append, nonPushOpCount_append]
      cases either <;> change _ + 1 + _ = _ <;> omega
    dsimp only
    rw [cost, code]
    simp only [Witness.combine, List.length_append, List.reverse_append]
    exact ⟨by omega, finish.weakenPeak (by simp; omega)⟩

mutual
/-- Generated B and V branches execute under the enclosing spend's signing script. -/
inductive SignatureBranch : CoreFragment → Bool → Prop where
  | zero : SignatureBranch .zero true
  | one : SignatureBranch .one true
  | hash (l : HashLock) : SignatureBranch l.fragment true
  | verifyHash (l : HashLock) : SignatureBranch (.v l.fragment) false
  | pkh (k : PubKey) : SignatureBranch (.c (.pk_h k)) true
  | verifyPkh (k : PubKey) : SignatureBranch (.v (.c (.pk_h k))) false
  | pk (k : PubKey) : SignatureBranch (.c (.pk_k k)) true
  | verifyPk (k : PubKey) : SignatureBranch (.v (.c (.pk_k k))) false
  | multi (k : Nat) (keys : List PubKey) : SignatureBranch (.multi k keys) true
  | verifyMulti (k : Nat) (keys : List PubKey) : SignatureBranch (.v (.multi k keys)) false
  | andV {x y r} : SignatureBranch x false → SignatureBranch y r → SignatureBranch (.and_v x y) r
  | orC {x y} : SignatureBranch x true → SignatureBranch y false → SignatureBranch (.or_c x y) false
  | orD {x y} : SignatureBranch x true → SignatureBranch y true → SignatureBranch (.or_d x y) true
  | andor {x y z r} : SignatureBranch x true → SignatureBranch y r → SignatureBranch z r →
      SignatureBranch (.andor x y z) r
  | andB {x y} : SignatureBranch x true → SignatureWBranch y → SignatureBranch (.and_b x y) true
  | orB {x y} : SignatureBranch x true → SignatureWBranch y → SignatureBranch (.or_b x y) true
  | thresh {k x xs} : SignatureBranch x true → (∀ y ∈ xs, SignatureWBranch y) →
      SignatureBranch (.thresh k (x :: xs)) true

/-- The swap wrapper consumes exactly one generated argument. The altstack
wrapper can protect the saved value across a child of any arity. -/
inductive SignatureWBranch : CoreFragment → Prop where
  | alt {x} : SignatureBranch x true → SignatureWBranch (.a x)
  | swap {x} : SignatureBranch x true →
      (∀ env sat w, generatedRow env x sat = some w → w.length = 1) → SignatureWBranch (.s x)
end

theorem SignatureWBranch.swapPk (k : PubKey) : SignatureWBranch (.s (.c (.pk_k k))) := by
  apply SignatureWBranch.swap (.pk k)
  intro env sat w gen
  cases sat <;> cases h : env.signatureFor k <;> simp_all [generatedRow, List.singleton] <;> subst w <;> rfl

theorem SignatureWBranch.swapOfType {x ty} (child : SignatureBranch x true)
    (typed : HasType .p2wsh (.s x) ty) (allowed : fragmentAllowed x = true) : SignatureWBranch (.s x) := by
  cases typed with
  | s_wrap tx one =>
    exact .swap child (fun env sat _ gen => (generated_arity tx allowed env sat gen).2 one)

mutual
theorem signatureBranch_rows {t root f r} (s : Spend t root) (run : Run s) (tree : SignatureBranch f r)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (locks : ∀ l ∈ f.hashLocks, l ∈ root.hashLocks)
    (member : ∀ e ∈ compileConcrete f, e ∈ compileConcrete root) : DynamicRows s f r := by
  cases tree with
  | zero => exact DynamicRows.constant s false
  | one => exact DynamicRows.constant s true
  | hash l => exact DynamicRows.hashLock s run l allowed (locks l (by cases l <;> exact .head _)) false
  | verifyHash l => exact DynamicRows.hashLock s run l allowed (locks l (by cases l <;> exact .head _)) true
  | pkh k => exact DynamicRows.pkh s run k (keys k (.head _)) false
  | verifyPkh k => exact DynamicRows.pkh s run k (keys k (.head _)) true
  | pk k => exact DynamicRows.pk s run k (keys k (.head _)) allowed false
  | verifyPk k => exact DynamicRows.pk s run k (keys k (.head _)) allowed true
  | multi k ks => exact DynamicRows.multi s run allowed keys false
  | verifyMulti k ks => exact DynamicRows.multi s run allowed keys true
  | andV lx rx | orC lx rx | orD lx rx | andB lx rx | orB lx rx =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    first | apply DynamicRows.andV | apply DynamicRows.shortCircuit false | apply DynamicRows.shortCircuit true
          | apply DynamicRows.boolean false | apply DynamicRows.boolean true
    all_goals first | apply signatureBranch_rows s run lx ax | apply signatureBranch_rows s run rx ay
                    | apply signatureWBranch_rows s run rx ay | skip
    all_goals intro item mem
    all_goals first
      | apply keys item; simp [CoreFragment.keys, mem]
      | apply locks item; simp [CoreFragment.hashLocks, mem]
      | apply member item; simp only [compileConcrete] at mem; simp [compileConcrete, compileWithKeyHash, mem]
  | andor guard left right =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    apply DynamicRows.andor member
    all_goals first | apply signatureBranch_rows s run guard ax | apply signatureBranch_rows s run left ay
                    | apply signatureBranch_rows s run right az
    all_goals intro item mem
    all_goals first
      | apply keys item; simp [CoreFragment.keys, mem]
      | apply locks item; simp [CoreFragment.hashLocks, mem]
      | apply member item; simp only [compileConcrete] at mem; simp [compileConcrete, compileWithKeyHash, mem]
  | @thresh k x xs head rest =>
    obtain ⟨ax, axs⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2
    apply DynamicRows.threshold allowed
    · exact signatureBranch_rows s run head ax
        (fun j m => keys j (List.mem_append_left _ m)) (fun l m => locks l (List.mem_append_left _ m))
        (fun e m => member e (thresholdChildMem (.head _) e m))
    · intro y m
      exact signatureWBranch_rows s run (rest y m) (permittedMember axs y m)
        (fun j h => keys j (TapscriptWitness.threshold_keys_member (List.mem_cons_of_mem x m) j h))
        (fun l h => locks l (TapscriptWitness.threshold_locks_member (List.mem_cons_of_mem x m) l h))
        (fun e h => member e (thresholdChildMem (List.mem_cons_of_mem x m) e h))
termination_by sizeOf f
decreasing_by
  all_goals subst_vars
  all_goals try have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  all_goals simp_wf
  all_goals omega

theorem signatureWBranch_rows {t root f} (s : Spend t root) (run : Run s) (tree : SignatureWBranch f)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (locks : ∀ l ∈ f.hashLocks, l ∈ root.hashLocks)
    (member : ∀ e ∈ compileConcrete f, e ∈ compileConcrete root) : DynamicWRows s f := by
  cases tree with
  | alt child | swap child _ =>
    first | apply DynamicWRows.alt | apply DynamicWRows.swap
    · apply signatureBranch_rows s run child allowed keys locks
      intro e h
      apply member
      simp only [compileConcrete] at h
      simp [compileConcrete, compileWithKeyHash, h]
    all_goals exact ‹∀ env sat w, _› s.env
termination_by sizeOf f
decreasing_by all_goals subst_vars; simp_wf
end

theorem signatureBranch_claims {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (tree : SignatureBranch f true) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  have rows := signatureBranch_rows s run tree s.compiled.allowed (fun _ h => h) (fun _ h => h) (fun _ h => h)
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
