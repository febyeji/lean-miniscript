import LeanMiniscript.Extraction.LegacyCompiledFragmentProofs
import LeanMiniscript.Extraction.LegacySpendObligations
import LeanMiniscript.Extraction.GeneratorEnvironmentProofs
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
  decide (s.flags.script.constScriptCode = true → (coreFindAndDelete s.compiled.bytes (coreSignaturePush falseElement)).2 = 0) &&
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
    Bool.not_eq_true', decide_eq_true_eq] at defaults
  refine ⟨rfl, admissible, p2sh, locks, keys, mal, ops, ?_, defaults.1.2, ?_, ?_, defaults.2⟩
  · intro k _ sig sel
    have h := (checkedSignature_iff s k sig).mp sel
    exact ⟨h.2.2.2, h.2.1⟩
  · intro sig used
    have zero : (coreFindAndDelete s.compiled.bytes (coreSignaturePush sig)).2 = 0 := by
      rcases used with ⟨rfl, on⟩ | ⟨k,_,sel⟩
      · exact defaults.1.1 on
      · exact ((checkedSignature_iff s k sig).mp sel).2.2.1
    exact Prod.ext (LegacyDeletion.unchanged_of_zero _ _ zero) zero
  · intro l _ b sel
    exact ((checkedOpening_iff s l b).mp sel).2

theorem defaultsOK_of_run {t f} (s : Spend t f) (run : Run s) : s.defaultsOK = true := by
  simp only [Spend.defaultsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, okUnit, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨fun on => congrArg Prod.snd (run.scriptCode _ (.inl ⟨rfl, on⟩)), run.emptyEncoding⟩, run.nonpreimages⟩

/-- Screening preserves the full pair of candidates, including the witness
bytes, flags and selected threshold rows, for an existing valid run. -/
theorem checked_candidates {t f} (s : Spend t f) (run : Run s) :
    satisfactionCandidates f s.checkedEnv = satisfactionCandidates f s.env := by
  apply GeneratorEnvironment.candidates_congr _ _ _ run.transaction.symm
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
