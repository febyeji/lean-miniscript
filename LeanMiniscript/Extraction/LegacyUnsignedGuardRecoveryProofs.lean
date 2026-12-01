import LeanMiniscript.Extraction.LegacyCompoundKeyRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties TapscriptWitness

private abbrev evalAt {t root} (s : Spend t root) (f : CoreFragment) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context

/-- A sequence of signature-free V guards. Each successful hash check
consumes its opening. CLTV and CSV leave the competing arguments in place. -/
inductive UnsignedGuards : CoreFragment → Prop where
  | hash (l : HashLock) : UnsignedGuards (.v l.fragment)
  | time (relative : Bool) (n : Nat) : UnsignedGuards (.v (lockFragment relative n))
  | andV {x y} : UnsignedGuards x → UnsignedGuards y → UnsignedGuards (.and_v x y)

/-- A passing guard sequence supplies the bytes and HASSIG flag of its
usable candidate, including when generation has not selected a parent arm. -/
theorem UnsignedGuards.input {t root f other} {s : Spend t root} (guards : UnsignedGuards f)
    (run : Run s) (mat : CompetingMaterial s other) (path : FragmentPath f root)
    (allowed : fragmentAllowed f = true) {xs alt rest bs} (seen : ∀ b ∈ xs, b ∈ other)
    (ok : evalAt s f xs alt = .success rest bs) :
    ∃ w, (satisfactionCandidates f s.env).sat = .usable w false ∧ xs = w.reverse ++ rest ∧ bs = alt := by
  induction guards generalizing xs alt rest bs with
  | hash l =>
    obtain ⟨top, lock, truth⟩ := evaluate_verify_input (compileConcrete_balancedControlFlow l.fragment) ok
    obtain ⟨b, eq, rfl, opens⟩ := hashLock_opening_input l (fun b h => mat.bound b (seen b h)) lock truth
    have member : l ∈ root.hashLocks := path.locks _ (by cases l <;> exact .head _)
    have lookup := mat.opening b (seen b (eq ▸ .head _)) l member opens
    exact ⟨[b], by cases l <;> simp [HashLock.fragment, hashCandidates, lookup], by simpa using eq, rfl⟩
  | time relative n =>
    obtain ⟨top, lock, _⟩ := evaluate_verify_input (compileConcrete_balancedControlFlow _) ok
    have valid : validTimelockArg n := by
      cases relative <;> simpa [lockFragment, fragmentAllowed, validTimelockArg] using allowed
    have dec : decodeScriptNum (scriptNum n) s.flags.script.minimalData maxTimelockScriptNumBytes = .ok n :=
      (TimelockExecutionFacts.of_validTimelockArg (flags := s.flags.script) valid).decoded
    have nn : ¬(n : Int) < 0 := by omega
    refine ⟨[], ?_⟩
    cases relative <;> simp only [lockFragment, compileConcrete, compileWithKeyHash, evaluate,
      Bool.false_eq_true, ↓reduceIte, dec, nn] at lock
    all_goals split at lock <;> try contradiction
    all_goals simp_all [lockFragment, run.transaction]
  | andV _ _ ix iy =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨mid, aux, guard, next⟩ := evaluate_append_success (compileConcrete_balancedControlFlow _) ok
    obtain ⟨u, hu, eq, rfl⟩ := ix ((FragmentPath.left .and_v .here).trans path) ax seen guard
    obtain ⟨v, hv, eq', rfl⟩ := iy ((FragmentPath.right .and_v .here).trans path) ay
      (fun b h => seen b (eq ▸ List.mem_append_right _ h)) next
    exact ⟨Witness.combine u v, by simp only [satisfactionCandidates, hu, hv]; rfl,
      by simp [Witness.combine, eq, eq', List.append_assoc], rfl⟩

private theorem sizeGuard_execution {t root f other} {s : Spend t root} (mat : CompetingMaterial s other)
    {xs alt out bs} (seen : ∀ b ∈ xs, b ∈ other) (ok : evalAt s (.j f) xs alt = .success out bs) :
    (∃ tail, xs = falseElement :: tail ∧ out = xs ∧ bs = alt) ∨ evalAt s f xs alt = .success out bs := by
  change evaluate _ (.op .OP_SIZE :: .op .OP_0NOTEQUAL :: .op .OP_IF :: (compileConcrete f ++ [.op .OP_ENDIF]))
    xs alt _ _ = _ at ok
  cases xs with
  | nil => simp [evaluate] at ok
  | cons x tail =>
    have dec := decodeScriptNum_scriptNat_of_le_maxScriptElementSize (mat.bound x (seen x (.head _))) s.flags.script.minimalData
    have splitBody := splitConditional_balanced_ifThen (suffix := []) (compileConcrete_balancedControlFlow f)
    simp only [List.append_nil] at splitBody
    have min (b : ByteArray) : minimalIfSatisfied s.flags.script s.context.sigVersion b := trivial
    by_cases empty : x.size = 0
    · obtain rfl := ByteArray.size_eq_zero_iff.mp empty
      rw [empty] at dec
      left
      refine ⟨tail, rfl, ?_⟩
      simp [evaluate, dec, min] at ok
      split at ok <;> simp_all [ConditionalFrame.select, selectConditionalBranches, evaluate]
    · have bit : ((x.size : Int) != 0) = true := bne_iff_ne.mpr (by omega)
      right
      simp [evaluate, dec, bit, min] at ok
      split at ok <;> simp_all [evalAt, ConditionalFrame.select, selectConditionalBranches]

/-- The size guard around a verified sequence followed by 1 has two unique
rows. An empty item skips the sequence. A nonempty item enters it and all
its locks must pass before the terminal 1 executes. -/
theorem ObservesB.unsignedGuard {t root v other} {s : Spend t root} (guards : UnsignedGuards v)
    (run : Run s) (mat : CompetingMaterial s other) (path : FragmentPath (.j (.and_v v .one)) root)
    (allowed : fragmentAllowed v = true) : ObservesB s other (.j (.and_v v .one)) := by
  intro xs alt out bs seen ok
  rcases sizeGuard_execution mat seen ok with ⟨tail, rfl, rfl, rfl⟩ | inner
  · refine ⟨false, [falseElement], tail, rfl, rfl, rfl, ?_, by simp⟩
    change dissatisfy (.j (.and_v v .one)) s.env = some [falseElement]
    change (((CandidateResult.usable [falseElement] false).select
      (((satisfactionCandidates v s.env).sat.combine .impossible).markNonCanonical.requireNonemptyRuntimeTop.markNonCanonical))).usableWitness? = _
    cases (satisfactionCandidates v s.env).sat <;> rfl
  · obtain ⟨mid, aux, guard, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow v) inner
    obtain ⟨w, gen, eq, rfl⟩ := guards.input run mat ((FragmentPath.wrapper .j (.left .and_v .here)).trans path)
      allowed seen guard
    simp [compileWithKeyHash, evaluate] at last
    refine ⟨true, w, mid, eq, last.1.symm, last.2.symm, ?_, ?_⟩
    · simp [generatedRow, satisfy, gen, CandidateResult.combine, CandidateResult.usable,
        CandidateResult.usableWitness?, SatisfactionCandidate.combine, CandidateStatus.combine, Witness.combine]
    · simp [CandidatePair.unsignedSat, gen, CandidateResult.combine, CandidateResult.usable, SatisfactionCandidate.combine]

/-- Two-row conditions for thresholds and compound keys. -/
inductive GuardCondition : CoreFragment → Prop where
  | signature {f} : SignatureLeaf f → GuardCondition f
  | unsigned {v} : UnsignedGuards v → GuardCondition (.j (.and_v v .one))

theorem GuardCondition.observes {t root f args other} {s : Spend t root} (cond : GuardCondition f)
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true) : ObservesB s other f := by
  cases cond with
  | signature leaf => exact leaf.observes run gen reuse policy mat path allowed
  | unsigned guards => exact .unsignedGuard guards run mat path (Bool.and_eq_true_iff.mp allowed).1

/-- A threshold can mix signature leaves and signature-free guards. Successful
unsigned positions are selected by thresholdPositions, even when additional
signature material is available for unselected siblings. -/
theorem guarded_threshold_p2sh_unique {k f fs} (s : Spend .p2sh (.thresh k (f :: fs))) (run : Run s)
    (key : CoreKeyPathChecker) (head : GuardCondition f)
    (children : ∀ c ∈ fs, ∃ x, GuardCondition x ∧ (c = .a x ∨ c = .s x)) :
    Claim s key .standardCanonicalNonMalleability :=
  threshold_p2sh_unique_of_observes s run key head children fun {_ _} gen reuse policy mat {_} cond =>
    cond.observes run gen reuse policy mat

/-- Standard P2SH uniqueness also holds when an andor in a compound key
uses a signature-free guard to select its PK or PKH arm. -/
theorem guarded_compound_key_p2sh_unique {f} (s : Spend .p2sh (.c f)) (run : Run s) (key : CoreKeyPathChecker)
    (prog : CompoundKeyProgram GuardCondition f) : Claim s key .standardCanonicalNonMalleability :=
  compound_key_p2sh_unique_of_observes s run key prog fun {_ _} gen reuse policy mat {_} cond =>
    cond.observes run gen reuse policy mat

end LeanMiniscript.Miniscript.Legacy
