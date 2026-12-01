import LeanMiniscript.Extraction.LegacyCompiledFragmentProofs
import LeanMiniscript.Extraction.LegacySpendObligations
import LeanMiniscript.Miniscript.SatisfactionAvailabilityProofs

namespace LeanMiniscript.Miniscript.Legacy
open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction LeanMiniscript.Properties

/-- Validate the supplied material against this input before selecting a
candidate. FindAndDelete takes the signature push from the same script that
is signed. Hashlock openings must have the generation protocol's 32 bytes. -/
def Spend.checkedEnv {t f} (s : Spend t f) : SatEnv :=
  { s.env with
    txCtx := s.context
    signatureFor := fun k => (s.env.signatureFor k).filter fun sig =>
      (checkSigEncodingFor s.flags.script .base sig k.bytes).isOk &&
      (coreFindAndDelete s.compiled.bytes (coreSignaturePush sig)).2 == 0 &&
      (s.oracles .base s.compiled.bytes).checkSig sig k.bytes s.context.sigHash
    preimageFor := fun l => (s.env.preimageFor l).filter (WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l) }

private theorem okUnit (result : Except ScriptError Unit) : result.isOk = true ↔ result = .ok () := by
  cases result with
  | ok u => cases u; decide
  | error _ => constructor <;> intro h <;> contradiction

theorem checkedSignature_iff {t f} (s : Spend t f) (k : PubKey) (b : ByteArray) :
    s.checkedEnv.signatureFor k = some b ↔ s.env.signatureFor k = some b ∧
      checkSigEncodingFor s.flags.script .base b k.bytes = .ok () ∧
      (coreFindAndDelete s.compiled.bytes (coreSignaturePush b)).2 = 0 ∧
      EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes b k.bytes := by
  simp [Spend.checkedEnv, Option.filter_eq_some_iff, okUnit, Spend.oracles, EcdsaTransaction.check_iff, and_assoc]

theorem checkedOpening_iff {t f} (s : Spend t f) (l : HashLock) (b : ByteArray) :
    s.checkedEnv.preimageFor l = some b ↔ s.env.preimageFor l = some b ∧
      WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b = true := by
  simp [Spend.checkedEnv, Option.filter_eq_some_iff]

/-- Empty signatures and selected nonpreimages are inputs to the negative
rows. These checks inspect the keys and locks occurring in the fragment. -/
def Spend.defaultsOK {t f} (s : Spend t f) : Bool :=
  (coreFindAndDelete s.compiled.bytes (coreSignaturePush falseElement)).2 == 0 &&
  f.keys.all (fun k => (checkSigEncodingFor s.flags.script .base falseElement k.bytes).isOk) &&
  f.hashLocks.all fun l => let b := s.env.nonPreimageFor l
    b.size == 32 && !WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b

/-- The fixed-input material and the finite checks on negative rows discharge
all cryptographic premises of the generated BASE run. -/
theorem checkedEnv_run {t f} (s : Spend t f) (defaults : s.defaultsOK = true)
    (admissible : s.flags.Admissible) (p2sh : t = .p2sh → s.flags.p2sh = true)
    (locks : s.flags.script.checkLockTimeVerify = true ∧ s.flags.script.checkSequenceVerify = true)
    (keys : f.NoDuplicateKeys) (mal : ∃ m, HasMalleability .p2wsh f m ∧ m.nonMalleable = true ∧ m.s = true)
    (ops : dissatisfactionOpsWithinLimit .p2wsh f = true) :
    Run {s with env := s.checkedEnv} := by
  simp only [Spend.defaultsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, okUnit,
    Bool.not_eq_true'] at defaults
  refine ⟨rfl, admissible, p2sh, locks, keys, mal, ops, ?_, defaults.1.2, ?_, ?_, defaults.2⟩
  · intro k _ sig sel
    have h := (checkedSignature_iff s k sig).mp sel
    exact ⟨h.2.2.2, h.2.1⟩
  · intro sig used
    have zero : (coreFindAndDelete s.compiled.bytes (coreSignaturePush sig)).2 = 0 := by
      rcases used with rfl | ⟨k,_,sel⟩
      · exact defaults.1.1
      · exact ((checkedSignature_iff s k sig).mp sel).2.2.1
    exact Prod.ext (LegacyDeletion.unchanged_of_zero _ _ zero) zero
  · intro l _ b sel
    exact ((checkedOpening_iff s l b).mp sel).2

theorem defaultsOK_of_run {t f} (s : Spend t f) (run : Run s) : s.defaultsOK = true := by
  simp only [Spend.defaultsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, okUnit, Bool.not_eq_true']
  exact ⟨⟨congrArg Prod.snd (run.scriptCode _ (.inl rfl)), run.emptyEncoding⟩, run.nonpreimages⟩

private theorem childLists (xs : List CoreFragment) : CoreFragment.keysList xs = xs.flatMap CoreFragment.keys ∧
    CoreFragment.hashLocksList xs = xs.flatMap CoreFragment.hashLocks := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [CoreFragment.keysList, CoreFragment.hashLocksList, ih.1, ih.2]

private theorem candidateEq (a b : SatEnv) (f : CoreFragment) (tx : a.txCtx = b.txCtx)
    (keys : ∀ k ∈ f.keys, a.signatureFor k = b.signatureFor k)
    (locks : ∀ l ∈ f.hashLocks, a.preimageFor l = b.preimageFor l ∧ a.nonPreimageFor l = b.nonPreimageFor l) :
    satisfactionCandidates f a = satisfactionCandidates f b := by
  cases f with
  | zero | one => rfl
  | pk_k k | pk_h k => simp [satisfactionCandidates, keyCandidates, keys k (by simp [CoreFragment.keys])]
  | after n | older n => simp [satisfactionCandidates, tx]
  | hash256 h | sha256 h | hash160 h | ripemd160 h =>
    obtain ⟨same, other⟩ := locks _ (.head _)
    simp [satisfactionCandidates, hashCandidates, same, other]
  | multi k ks =>
    have same : ks.map (legacyMultiKeyChoice · a) = ks.map (legacyMultiKeyChoice · b) := by
      apply List.map_congr_left
      intro key mem
      simp [legacyMultiKeyChoice, keys key mem]
    simp [satisfactionCandidates, legacyMultiCandidates, same]
  | multi_a k ks =>
    have same : ks.map (multiAKeyChoice · a) = ks.map (multiAKeyChoice · b) := by
      apply List.map_congr_left
      intro key mem
      simp [multiAKeyChoice, keys key mem]
    simp [satisfactionCandidates, multiACandidates, same]
  | a x | s x | c x | d x | v x | j x | n x =>
    simp only [satisfactionCandidates, candidateEq a b x tx keys locks]
  | and_v x y | and_b x y | or_b x y | or_c x y | or_d x y | or_i x y =>
    have xEq := candidateEq a b x tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    have yEq := candidateEq a b y tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    simp only [satisfactionCandidates, xEq, yEq]
  | andor x y z =>
    have xEq := candidateEq a b x tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    have yEq := candidateEq a b y tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    have zEq := candidateEq a b z tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    simp only [satisfactionCandidates, xEq, yEq, zEq]
  | thresh k xs =>
    have same : xs.map (satisfactionCandidates · a) = xs.map (satisfactionCandidates · b) := by
      apply List.map_congr_left
      intro x mem
      apply candidateEq a b x tx
      · intro j h
        exact keys j (by rw [CoreFragment.keys, (childLists xs).1]; exact List.mem_flatMap.mpr ⟨x,mem,h⟩)
      · intro l h
        exact locks l (by rw [CoreFragment.hashLocks, (childLists xs).2]; exact List.mem_flatMap.mpr ⟨x,mem,h⟩)
    simp only [satisfactionCandidates, satisfactionCandidatesList_eq_map, same]
termination_by sizeOf f
decreasing_by
  all_goals subst_vars
  all_goals try have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  all_goals simp_wf
  all_goals omega

/-- Screening preserves the full pair of candidates, including the witness
bytes, flags and selected threshold rows, for an existing valid run. -/
theorem checked_candidates {t f} (s : Spend t f) (run : Run s) :
    satisfactionCandidates f s.checkedEnv = satisfactionCandidates f s.env := by
  apply candidateEq _ _ _ run.transaction.symm
  · intro k mem
    cases sel : s.env.signatureFor k with
    | none => simp [Spend.checkedEnv, sel]
    | some sig =>
      obtain ⟨valid, encoded⟩ := run.signature k mem sig sel
      exact (checkedSignature_iff ..).mpr ⟨sel, encoded, congrArg Prod.snd (run.scriptCode sig (.inr ⟨k,mem,sel⟩)), valid⟩
  · intro l mem
    refine ⟨?_,rfl⟩
    cases sel : s.env.preimageFor l with
    | none => simp [Spend.checkedEnv, sel]
    | some b => exact (checkedOpening_iff ..).mpr ⟨sel,run.preimages l mem b sel⟩

/-- For every checked legacy composition, including nested thresholds, the
safe nonmalleable generator emits a final signed witness exactly when its
atom material satisfies the fragment. -/
theorem finalWitness_iff {t f m} (c : Compiled t f) (env : SatEnv) (mal : HasMalleability .p2wsh f m)
    (nm : m.nonMalleable = true) (signed : m.s = true) :
    (∃ w, satisfyFinal f env = some w) ↔ f.isSatisfiableWith env.material.atom = true := by
  rw [← satisfaction_possible c env]
  constructor
  · rintro ⟨w, gen⟩
    obtain ⟨candidate, present, _⟩ := satisfyFinal_some_candidate gen
    simp [CandidateResult.Possible, present]
  · exact finalWitness_of_possible_arity env (candidateArity f c.allowed) c.typed mal nm signed

theorem expressive_dissatisfaction {t f m} (c : Compiled t f) (env : SatEnv)
    (mal : HasMalleability .p2wsh f m) (nm : m.nonMalleable = true) (e : m.e = true) :
    ∃ w, dissatisfy f env = some w :=
  dissatisfaction_of_expressive_arity env (candidateArity f c.allowed) c.typed mal nm e

end LeanMiniscript.Miniscript.Legacy
