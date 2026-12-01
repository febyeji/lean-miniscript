import LeanMiniscript.Extraction.LegacyNumericRowProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

private def NonemptyTop {t root} (s : Spend t root) (w : Witness) : Prop :=
  ∃ top tail, w.reverse = top :: tail ∧ top.size ≠ 0 ∧
    (top.size ≤ 65 ∨ ∃ k ∈ root.keys, s.env.signatureFor k = some top)

private theorem nonemptyCombine {t root u v} {s : Spend t root} (h : NonemptyTop s u) :
    NonemptyTop s (Witness.combine u v) := by
  obtain ⟨top, tail, eq, facts⟩ := h
  exact ⟨top, tail ++ v.reverse, by simp [Witness.combine, eq], facts⟩

private theorem nonemptyOfType {t root f ty} (s : Spend t root) (run : Run s) (typed : HasType .p2wsh f ty)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (locks : ∀ l ∈ f.hashLocks, l ∈ root.hashLocks) (n : ty.mods.n = true)
    {w} (gen : satisfy f s.env = some w) : NonemptyTop s w := by
  cases typed with
  | pk_k k =>
    cases sel : s.env.signatureFor k <;> simp [sel, List.singleton] at gen
    subst w
    exact ⟨_, [], rfl, (run.signature k (keys _ (.head _)) _ sel).1.1, .inr ⟨k, keys _ (.head _), sel⟩⟩
  | pk_h k =>
    cases sel : s.env.signatureFor k <;> simp [sel] at gen
    subst w
    change KeyEncoding.validatePublicKey k.bytes = true at allowed
    have width : k.bytes.size = 33 ∨ k.bytes.size = 65 := by
      unfold KeyEncoding.validatePublicKey at allowed
      split at allowed
      · rename_i h; exact .inl (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
      · split at allowed
        · rename_i h; exact .inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
        · contradiction
    exact ⟨_, _, rfl, by omega, .inl (by omega)⟩
  | sha256 h | hash256 h | ripemd160 h | hash160 h =>
    simp only [satisfy_sha256, satisfy_hash256, satisfy_ripemd160, satisfy_hash160] at gen
    obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp gen
    have width : b.size = 32 := (of_decide_eq_true (run.preimages _ (locks _ (.head _)) _ hit)).1
    exact ⟨b, [], rfl, by omega, .inl (by omega)⟩
  | multi k ks pos _ =>
    obtain ⟨top, tail, j, eq, mem, selected⟩ := multi_satisfaction_top pos gen
    exact ⟨top, tail, eq, (run.signature j (keys j mem) _ selected).1.1, .inr ⟨j, keys j mem, selected⟩⟩
  | j_wrap child nz => exact nonemptyOfType s run child allowed keys locks nz gen
  | c_wrap child | n_wrap child | v_wrap child =>
    exact nonemptyOfType s run child allowed keys locks n gen
  | @and_v x y mx my tx ty _ | @and_b x y mx my tx ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨u, v, hu, hv, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
    rcases Bool.or_eq_true_iff.mp n with nx | both
    · apply nonemptyCombine
      exact nonemptyOfType s run tx ax (fun k h => keys _ (List.mem_append_left _ h))
        (fun l h => locks _ (List.mem_append_left _ h)) nx hu
    · obtain ⟨zero, ny⟩ := Bool.and_eq_true_iff.mp both
      have nil := List.length_eq_zero_iff.mp ((generated_arity tx ax s.env true hu).1 zero)
      subst u
      simpa [Witness.combine] using nonemptyOfType s run ty ay (fun k h => keys _ (List.mem_append_right _ h))
        (fun l h => locks _ (List.mem_append_right _ h)) ny hv
  | _ => contradiction
termination_by sizeOf f
decreasing_by all_goals subst_vars; simp_wf <;> omega

variable {t : Target} {root : CoreFragment}

private theorem sizeGuard (s : Spend t root) (top : StackElement) (st : RuntimeState)
    (active : st.conditions.all id = true) (small : top.size ≤ 520)
    (room : st.stack.length + st.altStack.length + 2 ≤ 1000) (budget : st.operationCount + 3 ≤ 201) :
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context
      [.op .OP_SIZE, .op .OP_0NOTEQUAL, .op .OP_IF] {st with stack := top :: st.stack} =
      .ok {st with
        stack := top :: st.stack
        conditions := ((top.size : Int) != 0) :: st.conditions
        operationCount := st.operationCount + 3} := by
  have dec := decodeScriptNum_scriptNat_of_le_maxScriptElementSize small s.flags.script.minimalData
  have bit (b : Bool) : castToBool (boolToElement b) = b := by cases b <;> rfl
  simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight, evaluate, checkRuntimeStack,
    show s.context.sigVersion = .base from rfl, active, maxOpsPerScript, maxStackSize, maxScriptElementSize,
    Nat.not_lt.mpr budget, show ¬201 < st.operationCount + 1 by omega, show ¬201 < st.operationCount + 1 + 1 by omega,
    show ¬1000 < st.stack.length + 1 + st.altStack.length by omega,
    show ¬1000 < st.stack.length + 1 + 1 + st.altStack.length by omega,
    dec, bit, ScriptElement.branchChoice, minimalIfSatisfied,
    bind, Except.bind, Except.map, pure, Except.pure]

private theorem guardCount (x : CoreFragment) : staticOpCount (.j x) = staticOpCount x + 4 := by
  change nonPushOpCount (([.op .OP_SIZE,.op .OP_0NOTEQUAL,.op .OP_IF] ++ compileConcrete x) ++ [.op .OP_ENDIF]) = _
  rw [nonPushOpCount_append, nonPushOpCount_append]
  change 3 + staticOpCount x + 1 = _
  omega

theorem BaseFrame.jNonempty {s : Spend t root} {x top rest out ops peak} (ne : top.size ≠ 0) (small : top.size ≤ 520)
    (child : BaseFrame s (compileConcrete x) (top :: rest) [out] ops peak) :
    BaseFrame s (compileConcrete (.j x)) (top :: rest) [out] (ops + 4) (max peak (rest.length + 2)) := by
  intro st active room fits
  have enter := sizeGuard s top {st with stack := rest ++ st.stack} active small (by simp; omega) (by dsimp; omega)
  have body := child {st with conditions := true :: st.conditions, operationCount := st.operationCount + 3}
    (by simpa using active) (by dsimp; omega) (by dsimp; omega)
  have close := endStep ⟨s.oracles .base,s.compiled.bytes⟩ s.flags.script s.context rfl
    {st with stack := out :: st.stack, operationCount := st.operationCount + 3 + ops} true (by simp; omega) (by dsimp; omega)
  change runSegment _ _ _ (([_,_,_] ++ compileConcrete x) ++ [.op .OP_ENDIF]) _ = _
  have flag : ((top.size : Int) != 0) = true := bne_iff_ne.mpr (by omega)
  simp only [List.cons_append, List.nil_append, flag] at enter body
  rw [runSegment_append, runSegment_append]
  simp only [List.cons_append, enter, body, close, Except.bind]
  rw [show st.operationCount + (ops + 4) = st.operationCount + 3 + ops + 1 by omega]
  rfl

theorem BaseFrame.jEmpty {s : Spend t root} {x} (member : ∀ e ∈ compileConcrete x, e ∈ compileConcrete root) :
    BaseFrame s (compileConcrete (.j x)) [falseElement] [falseElement] (staticOpCount x + 4) 2 := by
  intro st active room fits
  have enter := sizeGuard s falseElement st active (by decide) room (by omega)
  have skip := compiled_inactive_segment s.compiled ⟨s.oracles .base,s.compiled.bytes⟩ s.flags.script s.context rfl _
    (compileConcrete_balancedControlFlow x) member {st with stack := falseElement :: st.stack, conditions := false :: st.conditions, operationCount := st.operationCount + 3} rfl (by simp; omega) (by dsimp [staticOpCount] at *; omega)
  have close := endStep ⟨s.oracles .base,s.compiled.bytes⟩ s.flags.script s.context rfl
    {st with stack := falseElement :: st.stack, operationCount := st.operationCount + 3 + staticOpCount x} false
    (by simp; omega) (by dsimp; omega)
  change runSegment _ _ _ (([_,_,_] ++ compileConcrete x) ++ [.op .OP_ENDIF]) _ = _
  rw [runSegment_append, runSegment_append]
  simp only [List.cons_append, List.nil_append, enter, show ((falseElement.size : Int) != 0) = false from rfl,
    skip, close, Except.bind]
  rw [show st.operationCount + (staticOpCount x + 4) = st.operationCount + 3 + staticOpCount x + 1 by omega]

/-- Material beyond 65 bytes at the runtime top of a generated satisfaction
with modifier n must be a signature selected at a key in the root. -/
theorem generated_nonempty_top {f ty} (s : Spend t root) (run : Run s) (typed : HasType .p2wsh f ty)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (locks : ∀ l ∈ f.hashLocks, l ∈ root.hashLocks) (nonzero : ty.mods.n = true) {w}
    (gen : satisfy f s.env = some w) :
    ∃ top rest, w.reverse = top :: rest ∧ top.size ≠ 0 ∧
      (top.size ≤ 65 ∨ ∃ k ∈ root.keys, s.env.signatureFor k = some top) :=
  nonemptyOfType s run typed allowed keys locks nonzero gen

theorem NumericRows.sizeGuard {framed : Bool} {s : Spend t root} {x m n} (child : NumericRows s x m framed)
    (unit : n.u = true → m.u = true) (member : ∀ e ∈ compileConcrete x, e ∈ compileConcrete root)
    (topBound : ∀ w, RowSelection framed w (satisfy x s.env = some w) → ∃ top rest, w.reverse = top :: rest ∧ top.size ≠ 0 ∧ top.size ≤ 520) :
    NumericRows s (.j x) n framed := by
  intro sat w gen
  cases sat with
  | false =>
    obtain rfl := CandidateResult.usable_false_select_witness gen.generated
    refine ⟨_, _, 0, BooleanResultFacts.canonical false n _, ⟨0, rfl, Nat.le_refl _⟩, ?_⟩
    dsimp only
    rw [guardCount]
    exact ⟨by change 1 ≤ _; omega, (BaseFrame.jEmpty (s := s) member).weakenPeak (by omega)⟩
  | true =>
    obtain ⟨top, rest, eq, ne, small⟩ := topBound w (gen.reuse gen.generated)
    obtain ⟨out, value, d, facts, charge, len, frame⟩ := child true w (gen.reuse gen.generated)
    rw [eq] at frame
    have step := BaseFrame.jNonempty ne small frame
    have length : w.length = rest.length + 1 := by simpa using congrArg List.length eq
    refine ⟨out, value, d, facts.monoUnit unit, charge, ?_⟩
    dsimp only
    rw [guardCount, eq, Nat.add_right_comm]
    exact ⟨by omega, step.weakenPeak (by omega)⟩

end LeanMiniscript.Miniscript.Legacy
