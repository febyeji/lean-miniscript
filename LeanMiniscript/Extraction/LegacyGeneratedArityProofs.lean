import LeanMiniscript.Extraction.LegacyGeneratedBranchProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script

private theorem wModifiers {f ty} (typed : HasType .p2wsh f ty) (base : ty.base = .W) :
    ty.mods.z = false ∧ ty.mods.o = false := by
  cases typed <;> simp_all [branchBase]

/-- The legacy generator respects the zero- and one-argument modifiers on
both usable projections, including under thresholds. This only depends
on the typing and constructor checks, so the environment is arbitrary. -/
theorem generated_arity {f ty} (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true)
    (env : SatEnv) (sat : Bool) {w} (gen : generatedRow env f sat = some w) :
    (ty.mods.z = true → w.length = 0) ∧ (ty.mods.o = true → w.length = 1) := by
  cases typed with
  | zero | one =>
    cases sat <;> simp_all [generatedRow]
    contradiction
  | pk_k k =>
    cases sat <;> cases lookup : env.signatureFor k <;> simp_all [generatedRow, List.singleton] <;> subst w <;> rfl
  | pk_h | multi | a_wrap | s_wrap => simp
  | after n =>
    by_cases ok : locktimeSatisfied n env.txCtx <;> cases sat <;> simp_all [generatedRow] <;> contradiction
  | older n =>
    by_cases ok : sequenceSatisfied n env.txCtx <;> cases sat <;> simp_all [generatedRow] <;> contradiction
  | sha256 h | hash256 h | ripemd160 h | hash160 h =>
    cases sat
    · contradiction
    · change (hashCandidates _ env).sat.usableWitness? = some w at gen
      unfold hashCandidates at gen
      split at gen <;> simp [CandidateResult.usable, CandidateResult.usableWitness?] at gen
      subst w
      simp
  | d_wrap | or_i | multi_a => contradiction
  | c_wrap child =>
    obtain ⟨_, one⟩ := generated_arity child allowed env sat gen
    exact ⟨by simp, one⟩
  | n_wrap child => exact generated_arity child allowed env sat gen
  | v_wrap child =>
    cases sat
    · contradiction
    · exact generated_arity child allowed env true gen
  | j_wrap child _ =>
    constructor
    · simp
    · intro one
      cases sat with
      | true => exact (generated_arity child allowed env true gen).2 one
      | false =>
        rcases CandidateResult.select_usableWitness_cases gen with empty | used
        · have eq : w = [falseElement] := by simpa [CandidateResult.usable, CandidateResult.usableWitness?, eq_comm] using empty
          simp [eq]
        · have filtered := CandidateResult.markNonCanonical_usableWitness_iff.mp used
          have support : (satisfactionCandidates _ env).dsat.Supports (fun v => v.length = 1) :=
            fun _ row => (generated_arity child allowed env false row).2 one
          exact (support.requireNonemptyRuntimeTop w filtered).1
  | and_v tx ty _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨u, v, hu, hv, rfl⟩ := andVRows sat gen
    obtain ⟨zx, ox⟩ := generated_arity tx ax env true hu
    obtain ⟨zy, oy⟩ := generated_arity ty ay env sat hv
    dsimp only at zx ox zy oy ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Witness.combine, List.length_append]
    grind
  | and_b tx ty | or_b tx _ ty _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    first | obtain ⟨a,b,u,v,hu,hv,_,rfl⟩ := booleanRows false sat gen
          | obtain ⟨a,b,u,v,hu,hv,_,rfl⟩ := booleanRows true sat gen
    obtain ⟨zx, ox⟩ := generated_arity tx ax env a hu
    obtain ⟨zy, oy⟩ := generated_arity ty ay env b hv
    dsimp only at zx ox zy oy ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, Witness.combine, List.length_append]
    grind
  | or_c tx _ _ ty | or_d tx _ _ ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    first | have parts := shortCircuitRows false sat gen | have parts := shortCircuitRows true sat gen
    rcases parts with ⟨_, hu⟩ | ⟨u,v,hu,hv,rfl⟩
    · obtain ⟨zx, ox⟩ := generated_arity tx ax env true hu
      dsimp only at zx ox ⊢
      simp only [Bool.and_eq_true]
      grind
    · obtain ⟨zx, ox⟩ := generated_arity tx ax env false hu
      obtain ⟨zy, _⟩ := generated_arity ty ay env sat hv
      dsimp only at zx ox zy ⊢
      simp only [Bool.and_eq_true, Witness.combine, List.length_append]
      grind
  | andor tx _ _ ty tz _ _ =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    obtain ⟨bit,u,v,hu,hv,rfl⟩ := andorRows sat gen
    obtain ⟨zx, ox⟩ := generated_arity tx ax env bit hu
    cases bit
    case false =>
      obtain ⟨zy, oy⟩ := generated_arity tz az env sat hv
      dsimp only at zx ox zy oy ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, Witness.combine, List.length_append]
      grind
    case true =>
      obtain ⟨zy, oy⟩ := generated_arity ty ay env sat hv
      dsimp only at zx ox zy oy ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, Witness.combine, List.length_append]
      grind
  | @thresh k x xs mx types tx _ _ ts shape _ _ =>
    cases ts with
    | nil =>
      have ax := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2).1
      obtain ⟨bit, hu⟩ := singletonThresholdRow allowed sat gen
      simpa [CorrectnessModifiers.allZ, CorrectnessModifiers.oneOWithRestZ, MiniType.modifiers] using
        generated_arity tx ax env bit hu
    | cons first _ =>
      obtain ⟨z, o⟩ := wModifiers first shape.1
      simp [CorrectnessModifiers.allZ, CorrectnessModifiers.oneOWithRestZ, MiniType.modifiers, z, o]
termination_by sizeOf f
decreasing_by all_goals subst_vars; simp_wf <;> omega

/-- The Bo typing premise of a legal swap fixes the one slot consumed by
the BASE frame, even when the child is a compound fragment. -/
theorem DynamicWRows.swapOfType {t root x ty} {s : Spend t root}
    (typed : HasType .p2wsh (.s x) ty) (allowed : fragmentAllowed x = true)
    (child : DynamicRows s x true) : DynamicWRows s (.s x) := by
  cases typed with
  | s_wrap tx one =>
    exact .swap child (fun sat _ row => (generated_arity tx allowed s.env sat row).2 one)

end LeanMiniscript.Miniscript.Legacy
