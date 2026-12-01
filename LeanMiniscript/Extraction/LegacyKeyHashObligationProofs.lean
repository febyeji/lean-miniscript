import LeanMiniscript.Extraction.LegacyKeyHashSpendProofs
import LeanMiniscript.Script.DerPolicyProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

private theorem finalPKH (k : PubKey) (env : SatEnv) :
    satisfyFinal (.c (.pk_h k)) env = (fun sig => [sig, k.bytes]) <$> env.signatureFor k := by
  cases sel : env.signatureFor k <;> simp [satisfyFinal, keyCandidates, sel, CandidateResult.finalWitness?,
    CandidateResult.usable]

private theorem keyMem (k : PubKey) : k ∈ (CoreFragment.c (.pk_h k)).keys := by simp [CoreFragment.keys]

private theorem verdict {k : PubKey} {t} (s : Spend t (.c (.pk_h k))) (run : Run s)
    (key : CoreKeyPathChecker) (args : Witness) (frame : s.Framed args) :
    s.verdict key args = (executeCoreScript s.flags s.context s.oracles
      { scriptBytes := s.compiled.bytes, stack := args.reverse }).bind (stackVerdict s.flags) := by
  obtain ⟨native, p2sh⟩ := pkh_output_shape s.compiled
  exact canonical_base_verdict _ _ _ _ _ _ _ frame.1 native (fun _ => p2sh)
    (fun h => ⟨run.p2sh h, frame.2 h, rfl⟩)

theorem pkhSatisfaction (t : Target) : Obligation .pkh t .satisfaction := by
  rintro _ ⟨k, rfl⟩ s run key args frame generated
  rw [finalPKH] at generated
  cases selected : s.env.signatureFor k with
  | none => simp [selected] at generated
  | some sig =>
    simp [selected] at generated
    subst args
    obtain ⟨valid, encoding⟩ := run.signature k (keyMem k) sig selected
    have clean := run.scriptCode sig (Or.inr ⟨k, keyMem k, selected⟩)
    have checked : pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes = .ok true :=
      (pk_transaction_iff ..).mpr (by simp [clean, valid, encoding])
    rw [verdict s run key _ frame, execute_pkh]
    simp [Spend.oracles, transactionSignatureOracle, CryptoOracle.pureLeanHashes] at checked ⊢
    rw [checked]
    simp [Except.bind, stackVerdict, requireTruthy, bind]
    rfl

theorem pkhDissatisfaction (t : Target) : Obligation .pkh t .dissatisfaction := by
  rintro _ ⟨k, rfl⟩ s run key args frame generated
  simp at generated
  subst args
  have clean := run.scriptCode falseElement (Or.inl rfl)
  have checked : pkCheck s.flags.script s.context s.oracles s.compiled.bytes falseElement k.bytes = .ok false := by
    simp only [pkCheck, clean]
    exact checkSigWithEncoding_empty (ecdsa := (s.oracles .base s.compiled.bytes).checkSig)
      (schnorr := (s.oracles .base s.compiled.bytes).checkSchnorrSig) (ctx := s.context)
      (run.emptyEncoding k (keyMem k)) rfl
  rw [verdict s run key _ frame, execute_pkh]
  simp [Spend.oracles, transactionSignatureOracle, CryptoOracle.pureLeanHashes] at checked ⊢
  rw [checked]
  rfl

theorem pkhResourceLimits (t : Target) : Obligation .pkh t .resourceLimits := by
  rintro _ ⟨k, rfl⟩ s run key args frame (sat | dsat) e failed
  · have selected : satisfyFinal (.c (.pk_h k)) s.env = some args := by simpa [finalPKH] using sat
    rw [pkhSatisfaction t _ ⟨k, rfl⟩ s run key args frame selected] at failed
    contradiction
  · rw [pkhDissatisfaction t _ ⟨k, rfl⟩ s run key args frame dsat] at failed
    cases failed
    rfl

/-- An admissible SEC key cannot double as a strict DER signature. -/
private theorem sec_not_signature {k : PubKey} {t} (c : Compiled t (.c (.pk_h k)))
    {f : ScriptFlags} (strict : f.strictEncoding = true) :
    checkSigEncodingFor f .base k.bytes k.bytes ≠ .ok () := by
  have valid : KeyEncoding.validatePublicKey k.bytes = true := c.allowed
  have shape : (k.bytes.size = 33 ∧ (k.bytes[0]! = 2 ∨ k.bytes[0]! = 3)) ∨
      (k.bytes.size = 65 ∧ k.bytes[0]! = 4) := by
    unfold KeyEncoding.validatePublicKey at valid
    split at valid
    · rename_i test
      left; simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using test
    · split at valid
      · rename_i test
        right; simpa only [Bool.and_eq_true, beq_iff_eq] using test
      · contradiction
  have ne : k.bytes.size ≠ 0 := by rcases shape with h | h <;> omega
  have bad : isValidSignatureEncoding k.bytes = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tag := ((DerPolicy.strict_iff _).mp h).2.2.1
    rcases shape with ⟨_, h|h⟩ | ⟨_,h⟩ <;> rw [h] at tag <;> contradiction
  simp [checkSigEncodingFor, checkECDSAEncoding, checkSignatureEncoding, ne, strict, bad, bind, Except.bind]

theorem pkhStandardCanonicalNonMalleability (t : Target) : Obligation .pkh t .standardCanonicalNonMalleability := by
  rintro _ ⟨k, rfl⟩ s run key args other _ frame _ policy generated reuse accepted
  rw [verdict s run key other frame, execute_pkh] at accepted
  cases rev : other.reverse with
  | nil => simp [rev, Except.bind] at accepted
  | cons pub rest =>
    simp only [rev] at accepted
    split at accepted
    · contradiction
    split at accepted
    · contradiction
    rename_i opening
    have memPub : pub ∈ other := List.mem_reverse.mp (by rw [rev]; simp)
    have hashEq : LeanHash160.hash160 pub = LeanHash160.hash160 k.bytes := (not_ne_iff.mp opening).symm
    have keyEq := reuse.keyHash pub memPub k (keyMem k) hashEq
    subst pub
    cases rest with
    | nil => contradiction
    | cons sig extra =>
      cases checked : pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes with
      | error e => simp [checked, Except.bind] at accepted
      | ok value =>
        have truth : ∀ b : Bool, castToBool (boolToElement b) = b := by decide
        cases value with
        | false => simp [checked, Except.bind, stackVerdict, requireTruthy, truth, bind] at accepted
        | true =>
          obtain ⟨guard, enc, valid⟩ := (pk_transaction_iff ..).mp checked
          rw [LegacyDeletion.unchanged_of_zero _ _ (guard policy.constScriptCode)] at valid
          have memSig : sig ∈ other := List.mem_reverse.mp (by rw [rev]; simp)
          have disclosed := reuse.signature sig memSig k (keyMem k) valid
          have notKey : sig ≠ k.bytes := fun eq => sec_not_signature s.compiled policy.strictEnc (eq ▸ enc)
          rw [finalPKH] at generated
          cases chosen : s.env.signatureFor k with
          | none => simp [chosen] at generated
          | some published =>
            simp [chosen] at generated
            subst args
            simp [notKey] at disclosed
            have empty : extra = [] := by
              cases extra with
              | nil => rfl
              | cons x xs =>
                simp [checked, Except.bind, stackVerdict, requireTruthy, truth, policy.cleanStack, bind,
                  throw, throwThe, MonadExceptOf.throw] at accepted
            exact congrArg s.scriptSig (by simpa [disclosed, empty] using congrArg List.reverse rev)

end LeanMiniscript.Miniscript.Legacy
