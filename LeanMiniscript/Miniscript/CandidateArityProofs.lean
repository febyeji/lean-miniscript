import LeanMiniscript.Miniscript.Validation

namespace LeanMiniscript.Miniscript.CoreFragment

/-- Numeric premises used by the candidate generator's structural and
initial-stack proofs. Neither SEC encoding nor timelock compatibility
affects the number of available rows. -/
def CandidateArity : CoreFragment → Prop
  | .a x | .s x | .c x | .d x | .v x | .j x | .n x => CandidateArity x
  | .and_v x y | .and_b x y | .or_b x y | .or_c x y | .or_d x y | .or_i x y =>
      CandidateArity x ∧ CandidateArity y
  | .andor x y z => CandidateArity x ∧ CandidateArity y ∧ CandidateArity z
  | .thresh k xs => k < MAX_BIP_ARITHMETIC_VALUE ∧ ∀ child, (_ : child ∈ xs) → CandidateArity child
  | .multi _ keys => validLegacyMultiKeyCount keys.length
  | .multi_a _ keys => validCheckSigAddMultiKeyCount keys.length
  | _ => True
termination_by f => sizeOf f
decreasing_by
  all_goals simp_all
  all_goals first | omega | (have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _); omega)

private theorem wellFormed_member {ctx : ScriptContext} {xs : List CoreFragment}
    (h : allWellFormed ctx xs) : ∀ c ∈ xs, WellFormed ctx c := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    intro x mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ h.1) (ih h.2 x)

theorem candidateArity_of_wellFormed {ctx : ScriptContext} (f : CoreFragment) (ok : f.WellFormed ctx) :
    f.CandidateArity := by
  cases f with
  | and_v x y | and_b x y => rw [CandidateArity]; exact ⟨candidateArity_of_wellFormed x ok.1, candidateArity_of_wellFormed y ok.2.1⟩
  | or_b x y | or_c x y | or_d x y | or_i x y => rw [CandidateArity]; exact ⟨candidateArity_of_wellFormed x ok.1, candidateArity_of_wellFormed y ok.2⟩
  | andor x y z => rw [CandidateArity]; exact ⟨candidateArity_of_wellFormed x ok.1, candidateArity_of_wellFormed y ok.2.1,
      candidateArity_of_wellFormed z ok.2.2.1⟩
  | a x | s x | c x | d x | v x | j x | n x => rw [CandidateArity]; exact candidateArity_of_wellFormed x ok
  | thresh k xs => rw [CandidateArity]; exact ⟨ok.2.2.2, fun child mem => candidateArity_of_wellFormed child (wellFormed_member ok.2.1 child mem)⟩
  | multi _ _ | multi_a _ _ => rw [CandidateArity]; exact ok.2.2.1
  | _ => simp [CandidateArity]
termination_by sizeOf f
decreasing_by
  all_goals simp_all
  all_goals first | omega | (have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _); omega)

theorem candidateArityList_of_wellFormed {ctx : ScriptContext} {xs : List CoreFragment}
    (h : allWellFormed ctx xs) : ∀ f ∈ xs, f.CandidateArity :=
  fun f mem => candidateArity_of_wellFormed f (wellFormed_member h f mem)

end LeanMiniscript.Miniscript.CoreFragment
