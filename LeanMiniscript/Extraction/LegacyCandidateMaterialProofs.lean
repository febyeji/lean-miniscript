import LeanMiniscript.Extraction.LegacyCompiledFragmentProofs
import LeanMiniscript.Extraction.LegacySpendObligations
import LeanMiniscript.Extraction.GeneratorEnvironmentProofs
import LeanMiniscript.Miniscript.SatisfactionAvailabilityProofs

namespace LeanMiniscript.Miniscript.Legacy
open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction LeanMiniscript.Properties

/-- Validate each signature on its input's CHECKSIG scriptCode. The
default screen keeps pushes absent from the script. The deletion-aware
screen also admits positive deletion counts with CONST_SCRIPTCODE off. -/
def Spend.checkedEnv {t f} (s : Spend t f) (allowDeletion : Bool := false) : SatEnv :=
  { s.env with
    txCtx := s.context
    signatureFor := fun k => (s.env.signatureFor k).filter fun sig =>
      (checkSigEncodingFor s.flags.script .base sig k.bytes).isOk &&
      ((allowDeletion && !s.flags.script.constScriptCode) ||
        (coreFindAndDelete s.compiled.bytes (coreSignaturePush sig)).2 == 0) &&
      (s.oracles .base (s.signingCode sig)).checkSig sig k.bytes s.context.sigHash
    preimageFor := fun l => (s.env.preimageFor l).filter (WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l) }

private theorem okUnit (result : Except ScriptError Unit) : result.isOk = true ↔ result = .ok () := by
  cases result with
  | ok u => cases u; decide
  | error _ => constructor <;> intro h <;> contradiction

theorem checkedSignature_iff {t f} (s : Spend t f) (k : PubKey) (b : ByteArray) (allowDeletion : Bool := false) :
    (s.checkedEnv allowDeletion).signatureFor k = some b ↔ s.env.signatureFor k = some b ∧
      checkSigEncodingFor s.flags.script .base b k.bytes = .ok () ∧
      ((allowDeletion = true ∧ s.flags.script.constScriptCode = false) ∨
        (coreFindAndDelete s.compiled.bytes (coreSignaturePush b)).2 = 0) ∧
      EcdsaTransaction.Accepts s.tx s.i.val s.amount .base (s.signingCode b) b k.bytes := by
  simp [Spend.checkedEnv, Option.filter_eq_some_iff, okUnit, Spend.oracles, EcdsaTransaction.check_iff, and_assoc]

theorem checkedOpening_iff {t f} (s : Spend t f) (l : HashLock) (b : ByteArray) (allowDeletion : Bool := false) :
    (s.checkedEnv allowDeletion).preimageFor l = some b ↔ s.env.preimageFor l = some b ∧
      WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b = true := by
  simp [Spend.checkedEnv, Option.filter_eq_some_iff]

/-- Empty signatures and selected nonpreimages are inputs to the negative
rows. These checks inspect the keys and locks occurring in the fragment. -/
def Spend.defaultsOK {t f} (s : Spend t f) : Bool :=
  decide (s.flags.script.constScriptCode = true → (coreFindAndDelete s.compiled.bytes (coreSignaturePush falseElement)).2 = 0) &&
  f.keys.all (fun k => (checkSigEncodingFor s.flags.script .base falseElement k.bytes).isOk) &&
  f.hashLocks.all fun l => let b := s.env.nonPreimageFor l
    b.size == 32 && !WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b

/-- Single-signature checks do not in general validate the scriptCode
left after CHECKMULTISIG deletes several different pushes. -/
theorem checkedEnv_run_of_joint {t f} (s : Spend t f) (allowDeletion : Bool)
    (joint : ({s with env := s.checkedEnv allowDeletion} : Spend t f).JointSignatures)
    (defaults : s.defaultsOK = true)
    (admissible : s.flags.Admissible) (p2sh : t = .p2sh → s.flags.p2sh = true)
    (locks : s.flags.script.checkLockTimeVerify = true ∧ s.flags.script.checkSequenceVerify = true)
    (keys : f.NoDuplicateKeys) (mal : ∃ m, HasMalleability .p2wsh f m ∧ m.nonMalleable = true ∧ m.s = true)
    (ops : dissatisfactionOpsWithinLimit .p2wsh f = true) :
    Run {s with env := s.checkedEnv allowDeletion} := by
  simp only [Spend.defaultsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, okUnit,
    Bool.not_eq_true', decide_eq_true_eq] at defaults
  refine ⟨rfl, admissible, p2sh, locks, keys, mal, ops, ?_, defaults.1.2, ?_, joint, ?_, defaults.2⟩
  · intro k _ sig sel
    have h := (checkedSignature_iff s k sig allowDeletion).mp sel
    exact ⟨h.2.2.2, h.2.1⟩
  · intro on sig used
    have zero : (coreFindAndDelete s.compiled.bytes (coreSignaturePush sig)).2 = 0 := by
      rcases used with rfl | ⟨k,_,sel⟩
      · exact defaults.1.1 on
      · have h := ((checkedSignature_iff s k sig allowDeletion).mp sel).2.2.1
        change s.flags.script.constScriptCode = true at on
        simpa [on] using h
    exact Prod.ext (LegacyDeletion.unchanged_of_zero _ _ zero) zero
  · intro l _ b sel
    exact ((checkedOpening_iff s l b allowDeletion).mp sel).2

/-- The default conservative screen discharges joint validation for all
selected groups, including those used by nested multisig children. -/
theorem checkedEnv_run {t f} (s : Spend t f) (defaults : s.defaultsOK = true)
    (admissible : s.flags.Admissible) (p2sh : t = .p2sh → s.flags.p2sh = true)
    (locks : s.flags.script.checkLockTimeVerify = true ∧ s.flags.script.checkSequenceVerify = true)
    (keys : f.NoDuplicateKeys) (mal : ∃ m, HasMalleability .p2wsh f m ∧ m.nonMalleable = true ∧ m.s = true)
    (ops : dissatisfactionOpsWithinLimit .p2wsh f = true) : Run {s with env := s.checkedEnv} := by
  apply checkedEnv_run_of_joint s false _ defaults admissible p2sh locks keys mal ops
  intro sigs _ selected k _ sig hs sel
  have clean (b) (hb : b ∈ sigs) :
      coreFindAndDelete s.compiled.bytes (coreSignaturePush b) = (s.compiled.bytes, 0) := by
    obtain ⟨j, _, lookup⟩ := selected b hb
    have zero : (coreFindAndDelete s.compiled.bytes (coreSignaturePush b)).2 = 0 := by
      simpa using ((checkedSignature_iff s j b).mp lookup).2.2.1
    exact Prod.ext (LegacyDeletion.unchanged_of_zero _ _ zero) zero
  have valid := ((checkedSignature_iff s k sig).mp sel).2.2.2
  change EcdsaTransaction.Accepts s.tx s.i.val s.amount .base (removeSignatures s.compiled.bytes sigs).1 sig k.bytes
  rw [removeSignatures_of_clean _ _ clean]
  simpa [Spend.signingCode, clean sig hs] using valid

theorem defaultsOK_of_run {t f} (s : Spend t f) (run : Run s) : s.defaultsOK = true := by
  simp only [Spend.defaultsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, okUnit, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨fun on => congrArg Prod.snd (run.scriptCode on _ (.inl rfl)), run.emptyEncoding⟩, run.nonpreimages⟩

/-- The conservative screen preserves both rows when its selected pushes
are absent from the BASE script. -/
theorem checked_candidates_of_allowed {t f} (s : Spend t f) (run : Run s) (allowDeletion : Bool)
    (clean : allowDeletion = false → ∀ k ∈ f.keys, ∀ sig, s.env.signatureFor k = some sig →
      (coreFindAndDelete s.compiled.bytes (coreSignaturePush sig)).2 = 0) :
    satisfactionCandidates f (s.checkedEnv allowDeletion) = satisfactionCandidates f s.env := by
  apply GeneratorEnvironment.candidates_congr _ _ _ run.transaction.symm
  · intro k mem
    cases sel : s.env.signatureFor k with
    | none => simp [Spend.checkedEnv, sel]
    | some sig =>
      obtain ⟨valid, encoded⟩ := run.signature k mem sig sel
      apply (checkedSignature_iff s k sig allowDeletion).mpr
      refine ⟨sel, encoded, ?_, valid⟩
      cases on : s.flags.script.constScriptCode with
      | false =>
        cases mode : allowDeletion with
        | false => exact .inr (clean mode k mem sig sel)
        | true => exact .inl ⟨rfl, rfl⟩
      | true => exact .inr (congrArg Prod.snd (run.scriptCode on sig (.inr ⟨k,mem,sel⟩)))
  · intro l mem
    refine ⟨?_,rfl⟩
    cases sel : s.env.preimageFor l with
    | none => simp [Spend.checkedEnv, sel]
    | some b => exact (checkedOpening_iff s l b allowDeletion).mpr ⟨sel,run.preimages l mem b sel⟩

/-- The deletion-aware screen preserves both candidates of every valid run. -/
theorem checked_candidates {t f} (s : Spend t f) (run : Run s) :
    satisfactionCandidates f (s.checkedEnv true) = satisfactionCandidates f s.env :=
  checked_candidates_of_allowed s run true (by simp)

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
