import LeanMiniscript.Extraction.LegacySpendObligations

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Psbt

private theorem pk_final (k : PubKey) (env : SatEnv) :
    satisfyFinal (.c (.pk_k k)) env = List.singleton <$> env.signatureFor k := by
  cases sel : env.signatureFor k <;> simp [satisfyFinal, keyCandidates, sel, CandidateResult.finalWitness?,
    CandidateResult.usable, List.singleton]

private theorem pk_mem (k : PubKey) : k ∈ (CoreFragment.c (.pk_k k)).keys := by simp [CoreFragment.keys]

private theorem verdict {k : PubKey} {t} (s : Spend t (.c (.pk_k k))) (run : Run s)
    (key : CoreKeyPathChecker) (args : Witness) (frame : s.Framed args) :
    s.verdict key args =
      (executeCoreScript s.flags s.context s.oracles { scriptBytes := s.compiled.bytes, stack := args.reverse }).bind (stackVerdict s.flags) := by
  obtain ⟨noProgram, noP2sh⟩ := pk_output_shape s.compiled
  exact canonical_base_verdict _ _ _ _ _ _ _ frame.1 noProgram (fun _ => noP2sh)
    (fun h => ⟨run.p2sh h, frame.2 h, rfl⟩)

private theorem accepted_sig {k : PubKey} {t} (s : Spend t (.c (.pk_k k))) (run : Run s)
    (key : CoreKeyPathChecker) {sig : ByteArray} (selected : s.env.signatureFor k = some sig)
    (frame : s.Framed [sig]) : s.verdict key [sig] = .ok () := by
  obtain ⟨valid, encoded⟩ := run.signature k (pk_mem k) sig selected
  have clean := run.scriptCode sig (Or.inr ⟨k, pk_mem k, selected⟩)
  have checked : pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes = .ok true :=
    (pk_transaction_iff ..).mpr (by simp [clean, valid, encoded])
  rw [verdict s run key _ frame, execute_pk]
  simp [checked, stackVerdict, requireTruthy, bind, Except.bind]
  rfl

private theorem rejected_empty {k : PubKey} {t} (s : Spend t (.c (.pk_k k))) (run : Run s)
    (key : CoreKeyPathChecker) (frame : s.Framed [falseElement]) :
    s.verdict key [falseElement] = .error (.script .evalFalse) := by
  have clean := run.scriptCode falseElement (Or.inl rfl)
  have check : pkCheck s.flags.script s.context s.oracles s.compiled.bytes falseElement k.bytes = .ok false := by
    simp only [pkCheck, clean]
    exact checkSigWithEncoding_empty (ecdsa := (s.oracles .base s.compiled.bytes).checkSig)
      (schnorr := (s.oracles .base s.compiled.bytes).checkSchnorrSig) (ctx := s.context)
      (run.emptyEncoding k (pk_mem k)) rfl
  rw [verdict s run key _ frame, execute_pk]
  simp [check, stackVerdict, requireTruthy, bind, Except.bind]

theorem pkSatisfaction (t : Target) : Obligation .pk t .satisfaction := by
  rintro _ ⟨k, rfl⟩ s run key args frame generated
  rw [pk_final] at generated
  cases selected : s.env.signatureFor k with
  | none => simp [selected] at generated
  | some sig =>
    simp [selected, List.singleton] at generated
    subst args
    exact accepted_sig _ run _ selected frame

theorem pkDissatisfaction (t : Target) : Obligation .pk t .dissatisfaction := by
  rintro _ ⟨k, rfl⟩ s run key args frame generated
  simp at generated
  subst args
  exact rejected_empty _ run _ frame

theorem pkResourceLimits (t : Target) : Obligation .pk t .resourceLimits := by
  rintro _ ⟨k, rfl⟩ s run key args frame (sat | dsat) e failed
  · have selected : satisfyFinal (.c (.pk_k k)) s.env = some args := by
      simpa [pk_final] using sat
    rw [pkSatisfaction t _ ⟨k, rfl⟩ s run key args frame selected] at failed
    contradiction
  · rw [pkDissatisfaction t _ ⟨k, rfl⟩ s run key args frame dsat] at failed
    cases failed
    rfl

theorem pkStandardCanonicalNonMalleability (t : Target) : Obligation .pk t .standardCanonicalNonMalleability := by
  rintro _ ⟨k, rfl⟩ s run key args other _ frame _ policy generated reuse accepted
  rw [verdict s run key other frame, execute_pk] at accepted
  split at accepted
  · contradiction
  cases rev : other.reverse with
  | nil => simp [rev, Except.bind] at accepted
  | cons sig extra =>
    cases ck : pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes with
    | error => simp [rev, ck, Except.bind] at accepted
    | ok checked =>
      have truth : ∀ b : Bool, castToBool (boolToElement b) = b := by decide
      cases checked with
      | false => simp [rev, ck, Except.bind, stackVerdict, requireTruthy, truth, bind] at accepted
      | true =>
        obtain ⟨guard, _, valid⟩ := (pk_transaction_iff ..).mp ck
        rw [LegacyDeletion.unchanged_of_zero _ _ (guard policy.constScriptCode)] at valid
        have mem : sig ∈ other := List.mem_reverse.mp (by rw [rev]; simp)
        have disclosed := reuse.signature sig mem k (pk_mem k) valid
        rw [pk_final] at generated
        cases chosen : s.env.signatureFor k with
        | none => simp [chosen] at generated
        | some published =>
          simp [chosen, List.singleton] at generated
          subst args
          simp at disclosed
          have empty : extra = [] := by
            by_contra ne
            cases extra with
            | nil => contradiction
            | cons x xs =>
              simp [rev, ck, Except.bind, stackVerdict, requireTruthy, truth, policy.cleanStack,
                bind, throw, throwThe, MonadExceptOf.throw] at accepted
          exact congrArg s.scriptSig (by simpa [disclosed, empty] using congrArg List.reverse rev)

end LeanMiniscript.Miniscript.Legacy
