import LeanMiniscript.Extraction.TransactionBoundaryProofs

namespace LeanMiniscript.Extraction.VerifyBoundary

open LeanMiniscript.Script LeanMiniscript.Bitcoin

private structure Supported {α : Type} (reason : String) (x : Except CoreVerificationError α) : Prop where
  ne : x ≠ .error (.unsupported reason)

private theorem supported_ite {α : Type} {reason : String} {c : Prop} [Decidable c]
    {x y : Except CoreVerificationError α} (hx : Supported reason x) (hy : Supported reason y) :
    Supported reason (if c then x else y) := by split <;> assumption

private theorem supported_bind {α β : Type} {reason : String} {x : Except CoreVerificationError α}
    {k : α → Except CoreVerificationError β} (hx : Supported reason x)
    (hk : ∀ a, Supported reason (k a)) : Supported reason (x >>= k) := by
  cases x with
  | ok a => exact hk a
  | error e => exact ⟨by simpa [bind, Except.bind] using hx.ne⟩

private theorem runtime_supported (reason : String) (oracle : ByteArray → CryptoOracle)
    (bytes : ByteArray) (pos offset : Nat) (script : Script) (state : RuntimeState)
    (flags : ScriptFlags) (ctx : TxContext) :
    Supported reason (evaluateScriptCodeRuntime oracle bytes pos offset script state flags ctx) := by
  induction script generalizing pos offset state ctx with
  | nil => rw [evaluateScriptCodeRuntime]; split <;> exact ⟨by simp⟩
  | cons element rest ih =>
    cases element <;> simp only [evaluateScriptCodeRuntime]
    all_goals repeat' first | exact ih .. | split | exact ⟨by simp⟩

/-- The raw decoder's fuel error is unreachable on every byte string.
The typed runtime has only Script and OP_CODESEPARATOR failures. -/
theorem executeCoreScript_supported (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (req : CoreScriptExecutionRequest)
    (reason : String) : executeCoreScript f ctx oracles req ≠ .error (.unsupported reason) := by
  rw [executeCoreScript_eq_executeTypedScript]
  unfold executeTypedScript
  split
  · simp
  · exact (runtime_supported ..).ne

private theorem scan_supported (reason : String) (bytes : ByteArray) :
    Supported reason (coreTapscriptHasOpSuccess bytes) := by
  constructor
  intro h
  have scan := (coreTapscriptHasOpSuccess_iff ..).mp h
  generalize 0 = pos at scan
  generalize eq : Except.error (α := Bool) (CoreVerificationError.unsupported reason) = v at scan
  induction scan with
  | next _ _ _ ih => exact ih eq
  | _ => cases eq

variable {reason : String} {exec : CoreScriptExecutor} {key : CoreKeyPathChecker}

private theorem witness_supported (runs : ∀ req, Supported reason (exec req))
    (f : CoreVerificationFlags) (req : CoreScriptExecutionRequest) :
    Supported reason (executeCoreWitnessScript exec f req) := by
  unfold executeCoreWitnessScript
  repeat' first
    | exact runs _
    | exact scan_supported ..
    | with_reducible apply supported_ite
    | with_reducible apply supported_bind
    | intro x
    | solve | constructor; simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  all_goals
    change Supported reason (match (x : Stack) with
      | [top] => if castToBool top then .ok () else .error (.script .evalFalse)
      | _ => .error (.script .cleanStack))
    split <;> try split
    all_goals exact ⟨by simp⟩

private theorem program_supported (runs : ∀ req, Supported reason (exec req))
    (keys : ∀ s p a, Supported reason (key s p a))
    (f : CoreVerificationFlags) (w : List ByteArray) (v : Nat) (p : ByteArray) (wrapped : Bool) :
    Supported reason (verifyCoreWitnessProgram exec f w v p wrapped key) := by
  unfold verifyCoreWitnessProgram
  repeat' first
    | exact witness_supported runs _ _
    | exact keys _ _ _
    | with_reducible apply supported_ite
    | with_reducible apply supported_bind
    | intro x
    | solve | constructor; simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    | split
  all_goals
    simp only [Except.mapError]
    split
    · rename_i err _
      cases err <;> exact ⟨by intro h; cases h⟩
    · exact ⟨by simp⟩

private theorem pair_supported {check : CoreWitnessVerifier}
    (runs : ∀ req, Supported reason (exec req))
    (programs : ∀ w v p b, Supported reason (check w v p b))
    (f : CoreVerificationFlags) (sig pub : ByteArray) (w : List ByteArray) :
    Supported reason (verifyCoreScripts exec check f sig pub w) := by
  have truthy (s : Stack) : Supported reason (requireTruthy s) := by
    constructor
    cases s <;> simp [requireTruthy]
    split <;> simp
  unfold verifyCoreScripts
  repeat' first
    | exact runs _
    | exact programs _ _ _ _
    | exact truthy _
    | with_reducible apply supported_ite
    | with_reducible apply supported_bind
    | intro x
    | solve | constructor; simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    | split

/-- A model-only error can come only from the injected key-path checker.
This holds even for flag combinations outside Core's asserted domain. -/
theorem core_supported (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (key : CoreKeyPathChecker)
    (sig pub : ByteArray) (w : List ByteArray) (reason : String)
    (keys : ∀ s p a, key s p a ≠ .error (.unsupported reason)) :
    coreVerifyScript f ctx oracles key sig pub w ≠ .error (.unsupported reason) := by
  have runs (req) : Supported reason (executeCoreScript f ctx oracles req) :=
    ⟨executeCoreScript_supported f ctx oracles req reason⟩
  exact (pair_supported (check := fun wire v p b =>
    verifyCoreWitnessProgram (executeCoreScript f ctx oracles) f wire v p b key)
      runs (program_supported runs (fun s p a => ⟨keys s p a⟩) f) f sig pub w).ne

/-- The input API supplies the checker on every path, including malformed
witnesses. Neither a placeholder checker nor decoder fuel can reject it. -/
theorem transaction_supported (f : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (i : Nat) (w : List ByteArray) (reason : String) :
    verifyTransactionInput f tx spent i w ≠ .error (.verification (.unsupported reason)) := by
  let base : TaprootSigHashContext := ⟨tx, spent, i, none, .keyPath⟩
  have keys (s p a) :
      checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr base s p a ≠ .error (.unsupported reason) := by
    rw [keyVerdict_eq]
    unfold keyVerdict
    repeat' first | split | simp
  rw [verifyTransactionInput_eq_core]
  cases TxContext.fromTaproot base .base with
  | error => simp
  | ok ctx =>
    have lift (v : Verdict) (h : v ≠ .error (.unsupported reason)) :
        v.mapError TransactionVerificationError.verification ≠
          .error (.verification (.unsupported reason)) := by
      cases v <;> simp_all [Except.mapError]
    exact lift _ (core_supported _ _ _ _ _ _ _ reason keys)

end LeanMiniscript.Extraction.VerifyBoundary
