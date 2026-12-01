import LeanMiniscript.Extraction.LegacyChildMultisigProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction TapscriptWitness CandidatePair

private theorem combine_item {left right : CandidateResult} {c item}
    (row : left.combine right = .candidate c) (usable : c.status = .usable)
    (canonical : c.origin = .canonical) (member : item ∈ c.witness) :
    ∃ part, (left = .candidate part ∨ right = .candidate part) ∧ part.status = .usable ∧
      part.origin = .canonical ∧ item ∈ part.witness := by
  cases left with
  | impossible => contradiction
  | candidate l =>
    cases right with
    | impossible => contradiction
    | candidate r =>
      obtain rfl := CandidateResult.candidate.inj row
      rcases List.mem_append.mp member with hr | hl
      · exact ⟨r, .inr rfl, (SatisfactionCandidate.combine_status_eq_usable_iff .. |>.mp usable).2,
          (SatisfactionCandidate.combine_origin_eq_canonical_iff .. |>.mp canonical).2, hr⟩
      · exact ⟨l, .inl rfl, (SatisfactionCandidate.combine_status_eq_usable_iff .. |>.mp usable).1,
          (SatisfactionCandidate.combine_origin_eq_canonical_iff .. |>.mp canonical).1, hl⟩

/-- An item in a canonical threshold assembly comes from a canonical usable
child row at its actual source index. Assembly traverses the children backwards. -/
private theorem assembled_item {positions : List Nat} (prior : List CandidatePair) {count c item}
    (row : assembleThreshold positions prior.length count prior = .candidate c)
    (usable : c.status = .usable) (canonical : c.origin = .canonical) (member : item ∈ c.witness) :
    ∃ j child part, prior.reverse[j]? = some child ∧
      (if j ∈ positions then child.sat else child.dsat) = .candidate part ∧
      part.status = .usable ∧ part.origin = .canonical ∧ item ∈ part.witness := by
  induction prior generalizing count c with
  | nil =>
    cases count <;> simp [assembleThreshold, CandidateResult.usable] at row
    subst c
    contradiction
  | cons child prior ih =>
    simp only [List.length_cons, assembleThreshold, Nat.add_one_sub_one] at row
    have combined : ∃ n, (assembleThreshold positions prior.length n prior).combine
        (if prior.length ∈ positions then child.sat else child.dsat) = .candidate c := by
      split at row
      · rename_i chosen
        cases count with
        | zero => contradiction
        | succ n => exact ⟨n, by simpa [chosen] using row⟩
      · exact ⟨count, by simp [*]⟩
    obtain ⟨_, combined⟩ := combined
    obtain ⟨part, sides, u, canon, hm⟩ := combine_item combined usable canonical member
    rcases sides with old | here
    · obtain ⟨j, src, p, atSrc, bits, usable, co, mem⟩ := ih old u canon hm
      have bound : j < prior.length := by simpa using (List.getElem?_eq_some_iff.mp atSrc).1
      exact ⟨j, src, p, by simpa [List.getElem?_append, bound] using atSrc, bits, usable, co, mem⟩
    · exact ⟨prior.length, child, part, by simp, here, u, canon, hm⟩

private theorem child_allowed {root child} (path : FragmentPath child root) (allowed : fragmentAllowed root = true) :
    fragmentAllowed child = true := by
  induction path with
  | here => exact allowed
  | wrapper op _ ih => cases op <;> first | exact ih allowed | contradiction
  | left op _ ih => cases op <;> first | exact ih (Bool.and_eq_true_iff.mp allowed).1 | contradiction
  | right op _ ih => cases op <;> first | exact ih (Bool.and_eq_true_iff.mp allowed).2 | contradiction
  | condition _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
  | thenBranch _ ih => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).2
  | elseBranch _ ih => exact ih (Bool.and_eq_true_iff.mp allowed).2
  | threshold _ _ _ _ ih => exact ih (permittedMember (Bool.and_eq_true_iff.mp allowed).2 _ (by simp))

private theorem threshold_valid {t root k children} (s : Spend t root) (path : FragmentPath (.thresh k children) root) :
    candidateThresholdValid k children.length := by
  have allowed := child_allowed path s.compiled.allowed
  simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
  exact ⟨by have := allowed.1.1.1; omega, allowed.1.1.2, ArithmeticScriptNatSafe.of_lt allowed.1.2⟩

/-- A competing signature for a key at index i forces the threshold generator
to include i. The threshold may lie under any wrapper, branch or threshold.
The canonical candidate and its chosen positions are recovered from the root
disclosure, including when the environment offers signatures for extra keys. -/
theorem checked_threshold_position {t root k children args other i child sig key} {s : Spend t root}
    (run : Run s) (generated : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath (.thresh k children) root)
    (atChild : children[i]? = some child)
    (member : key ∈ child.keys) (seen : sig ∈ other)
    (encoded : checkSigEncodingFor s.flags.script .base sig key.bytes = .ok ())
    (valid : EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes) :
    ∃ positions c, thresholdPositions k (satisfactionCandidatesList children s.env) = some positions ∧
      i ∈ positions ∧ (satisfactionCandidates child s.env).sat = .candidate c ∧
      c.status = .usable ∧ c.origin = .canonical ∧ sig ∈ c.witness := by
  have tested := threshold_keys_member (List.mem_of_getElem? atChild) key member
  obtain ⟨full, sat, usable, canonical, disclosed⟩ :=
    signature_discloses_child_satisfaction run generated reuse strict path seen tested encoded valid
  have guard := threshold_valid s path
  rw [satisfactionCandidates_thresh_sat _ _ _ guard, ← satisfactionCandidatesList_eq_map] at sat
  rcases thresholdSatisfaction_cases k (satisfactionCandidatesList children s.env) with fallback | ⟨pos, assembled, picked, built, result⟩
  · rw [fallback] at sat
    cases eq : selectExactly k (satisfactionCandidatesList children s.env) <;> rw [eq] at sat <;>
      cases sat; contradiction
  rw [result] at sat
  obtain rfl := CandidateResult.candidate.inj sat
  rw [← List.length_reverse (as := satisfactionCandidatesList children s.env)] at built
  obtain ⟨j, pair, part, atPair, row, u, co, mem⟩ := assembled_item _ built usable canonical disclosed
  simp only [List.reverse_reverse, satisfactionCandidatesList_eq_map, List.getElem?_map] at atPair
  obtain ⟨src, atSrc, rfl⟩ := Option.map_eq_some_iff.mp atPair
  have srcPath := (FragmentPath.of_threshold_member k (List.mem_of_getElem? atSrc) .here).trans path
  have roles : TapscriptWitness.Material src s.env sig := by
    have lookup : (if j ∈ pos then (satisfactionCandidates src s.env).sat else (satisfactionCandidates src s.env).dsat).usableWitness? =
        some part.witness := by simp [row, CandidateResult.usableWitness?, u]
    split at lookup
    · exact (candidates_material src s.env).1 _ lookup _ mem
    · exact (candidates_material src s.env).2 _ lookup _ mem
  have keySrc := (checked_source_signature run reuse strict seen (path.keys _ tested) srcPath.keys srcPath.locks roles encoded valid).1
  have same := threshold_key_position_unique (path.noDup run.typedKeys) atChild atSrc member keySrc
  subst j
  have sameChild := Option.some.inj (atChild.symm.trans atSrc)
  subst src
  by_cases chosen : i ∈ pos
  · exact ⟨pos, part, picked, chosen, by simpa [chosen] using row, u, co, mem⟩
  · rw [if_neg chosen] at row
    obtain ⟨empty, one, notKey⟩ := checked_signature_roles run strict encoded valid
    have absent := canonical_dsat_items child s.env (P := fun b => sig ≠ b) empty one
      (fun j hj => notKey j (srcPath.keys j hj)) part row u co sig mem
    exact (absent rfl).elim

/-- When competing execution has exposed the individual child rows, their
truth count and checked signed slots determine the entire threshold witness. -/
theorem threshold_row_agreement {t root k children args other expected competing bits blocks} {s : Spend t root}
    (run : Run s) (generated : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath (.thresh k children) root)
    (selected : satisfy (.thresh k children) s.env = some expected)
    (rows : ChoiceFrames (satisfactionCandidatesList children s.env) bits blocks) (count : bits.count true = k)
    (wire : competing.toInitialStack = (blocks.map Witness.toInitialStack).flatten)
    (checked : ∀ (i : Nat) child, children[i]? = some child → bits[i]? = some true →
      (satisfactionCandidates child s.env).unsignedSat = false → ∃ sig ∈ other, ∃ key ∈ child.keys,
        checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
          (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig key.bytes = .ok true) :
    competing = expected := by
  change (satisfactionCandidates (.thresh k children) s.env).sat.usableWitness? = some expected at selected
  rw [satisfactionCandidates_thresh_sat _ _ _ (threshold_valid s path), ← satisfactionCandidatesList_eq_map] at selected
  apply threshold_witness_agreement selected rows count wire
  intro positions chosen i pair atPair trueBit signed
  rw [satisfactionCandidatesList_eq_map, List.getElem?_map] at atPair
  obtain ⟨child, atChild, rfl⟩ := Option.map_eq_some_iff.mp atPair
  obtain ⟨sig, seen, key, member, verified⟩ := checked i child atChild trueBit signed
  have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes s.context.sigHash).mp
    (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true verified)
  obtain ⟨_, _, same, included, _⟩ := checked_threshold_position run generated reuse strict path atChild member seen
    (P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok verified) valid
  exact Option.some.inj (same.symm.trans chosen) ▸ included

end LeanMiniscript.Miniscript.Legacy
