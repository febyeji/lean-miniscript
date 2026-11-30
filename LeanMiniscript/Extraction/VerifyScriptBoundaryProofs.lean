import LeanMiniscript.Extraction.ScriptEquivalenceProofs
import LeanMiniscript.Extraction.TaprootScriptPathProofs

namespace LeanMiniscript.Extraction

open LeanMiniscript.Script LeanMiniscript.Bitcoin

/-- The flag implications asserted at the end of Core VerifyScript. -/
def CoreVerificationFlags.Admissible (f : CoreVerificationFlags) : Prop :=
  (f.cleanStack = true → f.p2sh = true ∧ f.witness = true) ∧
  (f.witness = true → f.p2sh = true)

namespace VerifyBoundary

abbrev Verdict := Except CoreVerificationError Unit

/-- A terminal verdict, an EvalScript premise, or a terminal witness-program
premise. Successful witness verification already satisfies CLEANSTACK. -/
inductive Rule where
  | done (result : Verdict)
  | eval (request : CoreScriptExecutionRequest) (next : Stack → Rule)
  | witness (version : Nat) (program : ByteArray) (wrapped : Bool)

inductive Judges (exec : CoreScriptExecutor) (check : CoreWitnessVerifier) (wire : List ByteArray) :
    Rule → Verdict → Prop where
  | done (result) : Judges exec check wire (.done result) result
  | failed {req next e} (run : exec req = .error e) : Judges exec check wire (.eval req next) (.error e)
  | continued {req next stack result} (run : exec req = .ok stack)
      (rest : Judges exec check wire (next stack) result) : Judges exec check wire (.eval req next) result
  | witness {v p wrapped result} (run : check wire v p wrapped = result) :
      Judges exec check wire (.witness v p wrapped) result

private def interpret (exec : CoreScriptExecutor) (check : CoreWitnessVerifier) (wire : List ByteArray) :
    Rule → Verdict
  | .done result => result
  | .eval req next => match exec req with
    | .error e => .error e
    | .ok stack => interpret exec check wire (next stack)
  | .witness v p wrapped => check wire v p wrapped

private theorem judges_iff {exec check wire rule result} :
    Judges exec check wire rule result ↔ interpret exec check wire rule = result := by
  constructor
  · intro h
    induction h with
    | done => rfl
    | failed run => simp [interpret, run]
    | continued run _ ih => simpa [interpret, run] using ih
    | witness run => exact run
  · intro h
    subst result
    induction rule with
    | done => exact .done _
    | witness => exact .witness rfl
    | eval req next ih =>
      cases run : exec req with
      | error e => simpa [interpret, run] using (Judges.failed (next := next) run (check := check) (wire := wire))
      | ok s => simpa [interpret, run] using Judges.continued run (ih s)

def truth (s : Stack) : Bool := s.head?.any castToBool

def finish (f : CoreVerificationFlags) (wire : List ByteArray) (s : Stack) : Rule :=
  if f.cleanStack && s.length != 1 then .done (.error (.script .cleanStack))
  else if f.witness && !wire.isEmpty then .done (.error .witnessUnexpected)
  else .done (.ok ())

/-- A recognized witness program selects exactly one terminal verifier.
Otherwise the remaining stack is checked before any unexpected witness. -/
def dispatch (f : CoreVerificationFlags) (wire : List ByteArray) (sig bytes : ByteArray)
    (wrapped : Bool) (s : Stack) : Rule :=
  match if f.witness then decodeCoreWitnessProgram? bytes else none with
  | none => finish f wire s
  | some (v, p) =>
    if wrapped then
      if sig != coreSignaturePush bytes then .done (.error .witnessMalleatedP2SH) else .witness v p true
    else if sig.size != 0 then .done (.error .witnessMalleated) else .witness v p false

def afterOutput (f : CoreVerificationFlags) (sig pub : ByteArray) (wire : List ByteArray)
    (saved initial : Stack) : Rule :=
  if !truth initial then .done (.error (.script .evalFalse))
  else if f.p2sh && coreScriptIsP2SH pub then
    if !coreScriptIsPushOnly sig then .done (.error .sigPushOnly)
    else match saved with
      | [] => .done (.error (.script .evalFalse))
      | redeem :: args => .eval { scriptBytes := redeem, stack := args } fun s =>
        if truth s then dispatch f wire sig redeem true s else .done (.error (.script .evalFalse))
  else dispatch f wire sig pub false initial

/-- Rules for the original script pair. P2SH spends restore the scriptSig
stack for the redeem script; a native spend uses the scriptPubKey's program. -/
def rules (f : CoreVerificationFlags) (sig pub : ByteArray) (wire : List ByteArray) : Rule :=
  if f.sigPushOnly && !coreScriptIsPushOnly sig then .done (.error .sigPushOnly)
  else .eval { scriptBytes := sig } fun saved =>
    .eval { scriptBytes := pub, stack := saved } (afterOutput f sig pub wire saved)

private theorem p2sh_no_program {pub : ByteArray} (h : coreScriptIsP2SH pub = true) :
    decodeCoreWitnessProgram? pub = none := by
  simp [coreScriptIsP2SH] at h
  obtain ⟨⟨⟨size, first⟩, _⟩, _⟩ := h
  rw [getElem!_pos pub 0 (by omega)] at first
  simp [decodeCoreWitnessProgram?, size, first]

/-- Core asserts a saved item exists when redemption starts. If scriptSig
left none, the P2SH output's first HASH160 already fails. -/
theorem p2sh_empty_stack (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (pub : ByteArray)
    (p2sh : coreScriptIsP2SH pub = true) :
    executeCoreScript f ctx oracles { scriptBytes := pub } = .error (.script .stackUnderflow) := by
  simp [coreScriptIsP2SH] at p2sh
  obtain ⟨⟨⟨size, first⟩, _⟩, _⟩ := p2sh
  have read : readCoreRawInstruction pub 0 = .ok ⟨0xa9, ByteArray.empty, 1⟩ := by
    simp only [readCoreRawInstruction, size, first]
    rfl
  have step : CoreScriptExecution.coreRawStep f ctx oracles { scriptBytes := pub }
      { runtime := { stack := [], altStack := [], weight := 0 } } ⟨0xa9, ByteArray.empty, 1⟩ =
      .error (.script .stackUnderflow) := by
    simp +decide [CoreScriptExecution.coreRawStep, opcodeFromByte?, removeSignatures, instructionSignatures,
      CoreScriptExecution.instructionContext, runtimeStep, chargeOperations, chargedOperationCount,
      opcodeKeyCount, runtimeInstruction, executeRuntimeElement, prepareValidationWeight,
      ScriptElement.underTimelockFlags, Except.map, bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [evaluate]
    rfl
  simp only [executeCoreScript, size]
  rw [CoreScriptExecution.executeCoreRawLoop]
  simp [size, read, step, Except.mapError, bind, Except.bind]

private theorem require_eq (s : Stack) : requireTruthy s =
    if truth s then .ok () else .error (.script .evalFalse) := by
  cases s <;> rfl

private theorem core_eq (exec : CoreScriptExecutor) (check : CoreWitnessVerifier)
    (f : CoreVerificationFlags) (valid : f.Admissible) (sig pub : ByteArray) (wire : List ByteArray) :
    verifyCoreScripts exec check f sig pub wire = interpret exec check wire (rules f sig pub wire) := by
  have p : (f.p2sh || f.cleanStack) = f.p2sh := by
    cases h : f.cleanStack with
    | false => simp
    | true => simp [(valid.1 h).1]
  have w : (f.witness || f.cleanStack) = f.witness := by
    cases h : f.cleanStack with
    | false => simp
    | true => simp [(valid.1 h).2]
  simp only [verifyCoreScripts, rules, p, w]
  by_cases guard : (f.sigPushOnly && !coreScriptIsPushOnly sig) = true
  · rw [if_pos guard, if_pos guard]
    rfl
  rw [if_neg guard, if_neg guard]
  cases hs : exec { scriptBytes := sig } with
  | error => simp [interpret, hs, bind, Except.bind]
  | ok saved =>
    cases hp : exec { scriptBytes := pub, stack := saved } with
    | error => simp [interpret, hs, hp, bind, Except.bind]
    | ok initial =>
      simp only [interpret, hs, hp, afterOutput, bind, Except.bind, require_eq]
      cases ht : truth initial with
      | false => rfl
      | true =>
        by_cases sh : (f.p2sh && coreScriptIsP2SH pub) = true
        · have noNative := p2sh_no_program (Bool.and_eq_true_iff.mp sh).2
          cases push : coreScriptIsPushOnly sig with
          | false => cases f.witness <;> simp [sh, noNative, interpret, throw, throwThe, MonadExceptOf.throw]
          | true =>
            cases saved with
            | nil => cases f.witness <;> simp [sh, noNative, interpret, throw, throwThe, MonadExceptOf.throw]
            | cons redeem args =>
              cases run : exec { scriptBytes := redeem, stack := args } with
              | error => cases f.witness <;> simp [sh, noNative, interpret, run]
              | ok s =>
                cases fw : f.witness <;> cases top : truth s <;>
                  cases prog : decodeCoreWitnessProgram? redeem <;>
                  simp [*, dispatch, finish, interpret,
                    apply_ite (interpret exec check wire), pure, Except.pure,
                    throw, throwThe, MonadExceptOf.throw]
                all_goals split <;> first | rfl | (split <;> rename_i h <;> rw [h])
        · cases fw : f.witness <;> cases prog : decodeCoreWitnessProgram? pub <;>
            simp [fw, sh, prog, dispatch, finish, interpret, apply_ite (interpret exec check wire),
              pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          split <;> first | rfl | (split <;> rename_i h <;> rw [h])

/-- Raw EvalScript and VerifyWitnessProgram resolve every premise of the
boundary judgment, including failures in the redeem or witness program. -/
def RawJudgment (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker)
    (sig pub : ByteArray) (wire : List ByteArray) : Verdict → Prop :=
  let exec := executeCoreScript f ctx oracles
  Judges exec (fun w v p wrapped => verifyCoreWitnessProgram exec f w v p wrapped keyPath)
    wire (rules f sig pub wire)

theorem coreVerifyScript_iff (f : CoreVerificationFlags) (valid : f.Admissible) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker)
    (sig pub : ByteArray) (wire : List ByteArray) (result : Verdict) :
    coreVerifyScript f ctx oracles keyPath sig pub wire = result ↔
      RawJudgment f ctx oracles keyPath sig pub wire result := by
  unfold coreVerifyScript verifyScriptWith RawJudgment
  rw [judges_iff, core_eq _ _ _ valid]

theorem typedVerifyScript_iff (f : CoreVerificationFlags) (valid : f.Admissible) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (keyPath : CoreKeyPathChecker)
    (sig pub : ByteArray) (wire : List ByteArray) (result : Verdict) :
    typedVerifyScript f ctx oracles keyPath sig pub wire = result ↔
      RawJudgment f ctx oracles keyPath sig pub wire result := by
  rw [← coreVerifyScript_eq_typedVerifyScript, coreVerifyScript_iff _ valid]

/-- The same judgment can be discharged by the transaction-level native
Taproot verdict, including its script-path and OP_SUCCESS equations. -/
theorem nativeTaproot_iff (f : CoreVerificationFlags) (valid : f.Admissible) (oracle : CryptoOracle)
    (tx : Transaction) (spent : Array TxOutput) (index : Nat) (out : ByteArray) (wire : List ByteArray)
    {ctx : TxContext} (setup : TxContext.fromTaproot ⟨tx, spent, index, none, .keyPath⟩ = .ok ctx)
    (size : out.size = 32) (truthy : castToBool out = true) (active : f.witness = true) (result : Verdict) :
    let pub := ByteArray.mk #[0x51, 0x20] ++ out
    verifyNativeTaprootTransaction oracle f tx spent index ByteArray.empty pub wire = result ↔
      RawJudgment f ctx (fun _ _ => oracle) (checkNativeTaprootKeyPath oracle ⟨tx, spent, index, none, .keyPath⟩)
        ByteArray.empty pub wire result := by
  dsimp only
  rw [← coreVerifyScript_iff _ valid, verifyNativeTaprootTransaction_eq_witness size truthy (by simp [active]) setup]
  unfold coreVerifyScript verifyScriptWith
  rw [verifyCoreScripts_taproot_eq _ _ _ _ _ _ size truthy (by simp [active])]

end VerifyBoundary
end LeanMiniscript.Extraction
