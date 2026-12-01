import LeanMiniscript.Extraction.LegacyGuardedRecoveryProofs
import LeanMiniscript.Extraction.LegacyMultiObligationProofs
import LeanMiniscript.Extraction.LegacyCandidateMaterialProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction

open TapscriptWitness in
/-- Every disclosed BASE signature checked for a child's key occurs in a usable
canonical satisfaction of that child, even when the child lies under a branch. -/
theorem signature_discloses_child_satisfaction {t root child args other} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath child root)
    {sig key} (seen : sig ∈ other) (hk : key ∈ child.keys)
    (encoded : checkSigEncodingFor s.flags.script .base sig key.bytes = .ok ())
    (valid : EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes) :
    ∃ c, (satisfactionCandidates child s.env).sat = .candidate c ∧ c.status = .usable ∧
      c.origin = .canonical ∧ sig ∈ c.witness := by
  obtain ⟨empty, one, pubkey⟩ := checked_signature_roles run strict encoded valid
  let P := fun b : ByteArray => b = sig → ∃ c, (satisfactionCandidates child s.env).sat = .candidate c ∧
    c.status = .usable ∧ c.origin = .canonical ∧ sig ∈ c.witness
  have he : P falseElement := fun eq => (empty eq.symm).elim
  have ho : P trueElement := fun eq => (one eq.symm).elim
  have hole : CanonicalPairItems P (satisfactionCandidates child s.env) := by
    constructor
    · rintro c eq usable canonical item member rfl
      exact ⟨c, eq, usable, canonical, member⟩
    · exact canonical_dsat_items child s.env he ho (fun k mem eq => (pubkey k (path.keys _ mem) eq.symm).elim)
  have foreign {sibling} (sub : FragmentPath sibling root)
      (distinct : ∀ k ∈ child.keys, ∀ j ∈ sibling.keys, k ≠ j) :
      CanonicalPairItems P (satisfactionCandidates sibling s.env) := by
    have lift {r : CandidateResult} (h : r.Supports (Items (TapscriptWitness.Material sibling s.env))) : CanonicalItems P r := by
      rintro c eq usable _ item member rfl
      have origin := h c.witness (by simp [eq, CandidateResult.usableWitness?, usable]) item member
      have src := checked_source_signature run reuse strict seen (path.keys _ hk) sub.keys sub.locks origin encoded valid
      exact (distinct key hk key src.1 rfl).elim
    have trace := candidates_material sibling s.env
    exact ⟨lift trace.1, lift trace.2⟩
  have located := canonical_path_items path he ho foreign hole .here run.typedKeys
  obtain ⟨_, mal, nm, _⟩ := run.malleability
  have canonical := (candidateModifiers_of_arity s.env (candidateArity root s.compiled.allowed) s.compiled.typed mal).canonicalSat nm
  have published := reuse.signature sig seen key (path.keys _ hk) valid
  unfold satisfyFinal at gen
  cases eq : (satisfactionCandidates root s.env).sat with
  | impossible => simp [eq, CandidateResult.finalWitness?] at gen
  | candidate c =>
    cases status : c.status <;> cases signed : c.hasSig <;> simp [eq, CandidateResult.finalWitness?, status, signed] at gen
    exact located.1 c eq status (canonical c eq status) sig (gen.symm ▸ published) rfl

open TapscriptWitness in
/-- Locate a competing BASE signature in its own child's generated satisfaction.
The path may enter a threshold at any position. -/
theorem signature_in_child_satisfaction {t root child args other expected} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath child root)
    (selected : satisfy child s.env = some expected) {sig key} (seen : sig ∈ other) (hk : key ∈ child.keys)
    (encoded : checkSigEncodingFor s.flags.script .base sig key.bytes = .ok ())
    (valid : EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes) :
    sig ∈ expected := by
  obtain ⟨c, eq, usable, _, member⟩ := signature_discloses_child_satisfaction run gen reuse strict path seen hk encoded valid
  have same : c.witness = expected := by
    simpa [satisfy, eq, CandidateResult.usableWitness?, usable] using selected
  exact same ▸ member

private theorem evaluateKeyPushes (o : CryptoOracle) (flags : ScriptFlags) (ctx : TxContext)
    (keys : List PubKey) (suffix : Script) (xs alt : Stack) :
    evaluate o (compileKeyPushes keys ++ suffix) xs alt flags ctx =
      evaluate o suffix ((keys.map PubKey.bytes).reverse ++ xs) alt flags ctx := by
  induction keys generalizing xs with
  | nil => simp [compileKeyPushes]
  | cons k ks ih => simp [compileKeyPushes, evaluate, ih, List.append_assoc]

/-- A BASE multisig child consumes k signatures and the NULLDUMMY from the
incoming stack. NULLFAIL constrains every failed slot. The caller's stack
suffix and alternate stack are exposed on both results. -/
theorem competing_multi_input {o : CryptoOracle} {flags : ScriptFlags} {ctx : TxContext}
    {k : Nat} {keys : List PubKey} (threshold : k ≤ keys.length) (limit : keys.length ≤ 20)
    (base : ctx.sigVersion = .base) (dummy : flags.nullDummy = true) (null : flags.nullFail = true)
    {xs alt out bs} (ok : evaluate o (compileConcrete (.multi k keys)) xs alt flags ctx = .success out bs) :
    ∃ sigs tail value, xs = sigs ++ falseElement :: tail ∧ sigs.length = k ∧
      out = boolToElement value :: tail ∧ bs = alt ∧
      checkMultiSigFor o.checkSig flags ctx sigs (keys.map PubKey.bytes).reverse = .ok value ∧
      (value = false → ∀ sig ∈ sigs, sig = falseElement) := by
  have code : compileConcrete (.multi k keys) =
      .pushNum k :: (compileKeyPushes keys ++ [.pushNum keys.length, .op .OP_CHECKMULTISIG]) := rfl
  simp only [code, evaluate, evaluateKeyPushes] at ok
  simp only [decodeCheckMultiSigOperandsFor, base, reduceCtorEq, ↓reduceIte] at ok
  have dec := decode_multi_operands threshold limit xs flags
  simp only [List.cons_append, scriptNat] at dec
  rw [dec] at ok
  by_cases short : xs.length < k
  · simp [short] at ok
  rw [if_neg short] at ok
  let sigs := xs.take k
  have count : sigs.length = k := by simp [sigs, Nat.le_of_not_gt short]
  have parts := List.take_append_drop k xs
  change sigs ++ xs.drop k = xs at parts
  change (match checkMultiSigFor o.checkSig flags ctx sigs (keys.map PubKey.bytes).reverse with
    | .error e => ExecResult.failure e
    | .ok b => if b = true ∨ nullFailSatisfied flags sigs then
        match checkMultiSigDummy flags (xs.drop k).head? with
        | .error e => .failure e
        | .ok () => .success (boolToElement b :: (xs.drop k).tail) alt
      else .failure .sigNullFail) = .success out bs at ok
  cases rem : xs.drop k with
  | nil =>
    rw [rem] at ok
    simp only [List.head?_nil, checkMultiSigDummy] at ok
    split at ok <;> (try split at ok) <;> contradiction
  | cons d tail =>
    rw [rem] at parts
    rw [rem] at ok
    split at ok
    · contradiction
    · rename_i b matched
      split at ok
      · rename_i allowed
        by_cases hd : d = falseElement
        · subst d
          simp [checkMultiSigDummy, nullDummySatisfied, dummy, stackElementEq] at ok
          refine ⟨sigs, tail, b, parts.symm, count, ok.1.symm, ok.2.symm, matched, ?_⟩
          rintro rfl sig hs
          have nf := allowed.resolve_left (by decide)
          exact ByteArray.size_eq_zero_iff.mp ((nf.resolve_left (by simp [null])) sig hs)
        · have diff : stackElementEq d falseElement = false := by
            cases d; simpa [stackElementEq, falseElement, ByteArray.mk.injEq] using hd
          simp [checkMultiSigDummy, nullDummySatisfied, dummy, diff] at ok
      · contradiction

open TapscriptWitness in
theorem Recovers.multisig {t root args other k keys} {s : Spend t root} (run : Run s)
    (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.multi k keys) root)
    (threshold : k ≤ keys.length) (limit : keys.length ≤ 20) :
    Recovers s other (.multi k keys) false := by
  intro own selected xs alt out bs seen ok rest final
  obtain ⟨top, shape, truth⟩ := final
  obtain ⟨sigs, tail, value, input, count, output, rfl, matched, _⟩ :=
    competing_multi_input threshold limit rfl policy.nullDummy policy.nullFail ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj (shape.symm.trans output)
  have b : value = true := by cases value <;> exact truth
  subst value
  have wire := multisig_row_eq run reuse path.keys (path.noDup run.typedKeys) selected
    (fun sig h => seen sig (input ▸ List.mem_append_left _ h)) count matched
    (fun _ hs _ hk enc accepted => signature_in_child_satisfaction run gen reuse policy.strictEnc path selected hs hk enc accepted)
  simp [← wire, input, List.append_assoc]

end LeanMiniscript.Miniscript.Legacy
