import LeanMiniscript.Script.RuntimeLimitsProofs

namespace LeanMiniscript.Script.ReachedOracle

inductive Call where
  | sha256 (input : ByteArray) | hash256 (input : ByteArray)
  | ripemd160 (input : ByteArray) | hash160 (input : ByteArray)
  | ecdsa (sig key digest : ByteArray) | schnorr (sig key digest : ByteArray)
  deriving Repr

def Agrees (a b : CryptoOracle) : Call → Prop
  | .sha256 x => a.sha256 x = b.sha256 x
  | .hash256 x => a.hash256 x = b.hash256 x
  | .ripemd160 x => a.ripemd160 x = b.ripemd160 x
  | .hash160 x => a.hash160 x = b.hash160 x
  | .ecdsa s k h => a.checkSig s k h = b.checkSig s k h
  | .schnorr s k h => a.checkSchnorrSig s k h = b.checkSchnorrSig s k h

abbrev Agreement (a b : CryptoOracle) (calls : List Call) := ∀ q ∈ calls, Agrees a b q

def sigCalls (f : ScriptFlags) (ctx : TxContext) (s k : ByteArray) : List Call :=
  match checkSigEncodingFor f ctx.sigVersion s k with
  | .error _ => []
  | .ok _ => match ctx.sigVersion with
    | .base | .witnessV0 => [.ecdsa s k ctx.sigHash]
    | .tapscript =>
      if s.size = 0 ∨ k.size ≠ 32 then []
      else match signatureHashFor ctx s with
        | .error _ => []
        | .ok digest => [.schnorr (s.extract 0 64) k digest]

private theorem sig_eq (a b : CryptoOracle) (f : ScriptFlags) (ctx : TxContext) (s k : ByteArray)
    (h : Agreement a b (sigCalls f ctx s k)) :
    checkSigWithEncoding a.checkSig a.checkSchnorrSig f ctx s k =
      checkSigWithEncoding b.checkSig b.checkSchnorrSig f ctx s k := by
  unfold checkSigWithEncoding
  cases enc : checkSigEncodingFor f ctx.sigVersion s k with
  | error => rfl
  | ok u =>
    cases u
    unfold sigCalls at h
    rw [enc] at h
    suffices same : checkedVerifySigFor a.checkSig a.checkSchnorrSig ctx s k =
        checkedVerifySigFor b.checkSig b.checkSchnorrSig ctx s k by rw [same]
    cases v : ctx.sigVersion with
    | base | witnessV0 =>
      simp only [checkedVerifySigFor, v]
      exact congrArg Except.ok (h (.ecdsa s k ctx.sigHash) (by simp [v]))
    | tapscript =>
      by_cases empty : s.size = 0
      · simp [checkedVerifySigFor, v, empty]
      by_cases unknown : k.size ≠ 32
      · simp [checkedVerifySigFor, v, empty, unknown]
      cases hash : signatureHashFor ctx s with
      | error => simp [checkedVerifySigFor, v, empty, unknown, hash]
      | ok digest =>
        simp only [checkedVerifySigFor, v, empty, unknown, ↓reduceIte, beq_iff_eq, bne_iff_ne, hash]
        exact congrArg Except.ok (h (.schnorr (s.extract 0 64) k digest) (by simp [v, empty, unknown, hash]))

def multiCalls (a : CryptoOracle) (f : ScriptFlags) (ctx : TxContext) : Stack → Stack → List Call
  | [], _ | _, [] => []
  | sig :: sigs, key :: keys =>
    match checkSigEncodingFor f ctx.sigVersion sig key with
    | .error _ => []
    | .ok _ =>
      let rest := if a.checkSig sig key ctx.sigHash then sigs else sig :: sigs
      .ecdsa sig key ctx.sigHash :: (if rest.length > keys.length then [] else multiCalls a f ctx rest keys)
termination_by _ keys => keys.length

private theorem multi_eq (a b : CryptoOracle) (f : ScriptFlags) (ctx : TxContext) (sigs keys : Stack)
    (h : Agreement a b (multiCalls a f ctx sigs keys)) :
    checkMultiSigFor a.checkSig f ctx sigs keys = checkMultiSigFor b.checkSig f ctx sigs keys := by
  induction keys generalizing sigs with
  | nil => cases sigs <;> simp [checkMultiSigFor]
  | cons k ks ih =>
    cases sigs with
    | nil => simp [checkMultiSigFor]
    | cons s ss =>
      rw [checkMultiSigFor, checkMultiSigFor]
      cases enc : checkSigEncodingFor f ctx.sigVersion s k with
      | error => rfl
      | ok u =>
        cases u
        have eq := h (.ecdsa s k ctx.sigHash) (by simp [multiCalls, enc])
        change a.checkSig s k ctx.sigHash = b.checkSig s k ctx.sigHash at eq
        cases ans : a.checkSig s k ctx.sigHash <;>
          simp only [bind, Except.bind, ← eq, ans, Bool.false_eq_true, ↓reduceIte] <;>
          split <;> first | rfl | (apply ih; intro q mem; apply h q; simp only [multiCalls, enc, ans, Bool.false_eq_true, ↓reduceIte, List.mem_cons]; exact Or.inr (by simpa only [if_neg (by assumption)] using mem))

def instructionCalls (a : CryptoOracle) (f : ScriptFlags) (ctx : TxContext)
    (state : Stack) (el : ScriptElement) : List Call :=
  match el, state with
  | .op .OP_SHA256, x :: _ => [.sha256 x]
  | .op .OP_HASH256, x :: _ => [.hash256 x]
  | .op .OP_RIPEMD160, x :: _ => [.ripemd160 x]
  | .op .OP_HASH160, x :: _ => [.hash160 x]
  | .op .OP_CHECKSIG, k :: s :: _ | .op .OP_CHECKSIGVERIFY, k :: s :: _ => sigCalls f ctx s k
  | .op .OP_CHECKSIGADD, k :: n :: s :: _ =>
    if ctx.sigVersion ≠ .tapscript then []
    else match decodeCheckSigAddCount f ctx n with
      | .error _ => [] | .ok _ => sigCalls f ctx s k
  | .op .OP_CHECKMULTISIG, _ | .op .OP_CHECKMULTISIGVERIFY, _ =>
    match decodeCheckMultiSigOperandsFor f ctx state with
    | .error _ => [] | .ok ops => multiCalls a f ctx ops.signatures ops.pubkeys
  | _, _ => []

set_option maxHeartbeats 1000000 in
private theorem eval_eq (a b : CryptoOracle) (f : ScriptFlags) (ctx : TxContext)
    (el : ScriptElement) (st alt : Stack) (h : Agreement a b (instructionCalls a f ctx st el)) :
    evaluate a [el] st alt f ctx = evaluate b [el] st alt f ctx := by
  cases el <;> first | (rename_i op; guard_hyp op : Opcode; cases op) | skip
  case op.OP_CHECKMULTISIG =>
    rw [evaluate, evaluate]
    cases ops : decodeCheckMultiSigOperandsFor f ctx st with
    | error => rfl
    | ok frame =>
      have agree := multi_eq a b f ctx frame.signatures frame.pubkeys (by
        simpa only [instructionCalls, ops] using h)
      simp only [agree, evaluate]
  case op.OP_CHECKMULTISIGVERIFY =>
    rw [evaluate, evaluate]
    cases ops : decodeCheckMultiSigOperandsFor f ctx st with
    | error => rfl
    | ok frame =>
      have agree := multi_eq a b f ctx frame.signatures frame.pubkeys (by
        simpa only [instructionCalls, ops] using h)
      simp only [agree, evaluate]
  all_goals try (cases st with
    | nil => simp [evaluate]
    | cons x xs =>
      simp only [Agreement, instructionCalls, List.mem_singleton, forall_eq, Agrees] at h
      solve | simp only [evaluate, h])
  all_goals try (cases st with
    | nil => simp [evaluate]
    | cons k more =>
      cases more with
      | nil => simp [evaluate]
      | cons s rest => simp only [evaluate, sig_eq a b f ctx s k h])
  case op.OP_CHECKSIGADD =>
    cases st with
    | nil => simp [evaluate]
    | cons k tail =>
      cases tail with
      | nil => simp [evaluate]
      | cons n tail =>
        cases tail with
        | nil => simp [evaluate]
        | cons s more =>
          by_cases v : ctx.sigVersion ≠ .tapscript
          · simp [evaluate, v]
          · cases count : decodeCheckSigAddCount f ctx n <;> simp only [evaluate, v, ↓reduceIte, count]
            case ok => simp only [sig_eq a b f ctx s k (by simpa [instructionCalls, v, count] using h)]
  all_goals try (cases alt <;> solve | simp only [evaluate])
  all_goals try (solve | simp only [evaluate])
  all_goals
    have branch (v : Bool) : selectUnclosedConditional [] v = [] := by cases v <;> rfl
    clear h
    revert st
    intro tail
    iterate 6
      all_goals (cases tail <;> first | (solve | simp only [evaluate, branch] <;> rfl) | (rename_i x tail))

def callsBeforeExecution (a : CryptoOracle) (el : ScriptElement) (state : RuntimeState)
    (f : ScriptFlags) (ctx : TxContext) : List Call :=
  if el.pushSize > maxScriptElementSize ∨ state.conditions.all id = false then []
  else match prepareValidationWeight el state.stack f ctx state.weight with
    | .error _ => []
    | .ok _ => instructionCalls a f ctx state.stack (el.underTimelockFlags f)

private theorem execution_eq (a b : CryptoOracle) (el : ScriptElement) (state : RuntimeState)
    (f : ScriptFlags) (ctx : TxContext) (h : Agreement a b (callsBeforeExecution a el state f ctx)) :
    executeRuntimeElement a el state f ctx = executeRuntimeElement b el state f ctx := by
  by_cases big : el.pushSize > maxScriptElementSize
  · simp only [executeRuntimeElement, big, ↓reduceIte]; rfl
  by_cases active : state.conditions.all id = true
  · cases weight : prepareValidationWeight el state.stack f ctx state.weight with
    | error e =>
      unfold executeRuntimeElement
      simp only [big, ↓reduceIte, bind, Except.bind]
      split <;> first | rfl | (simp only [active, ↓reduceIte, weight])
    | ok w =>
      have eq := eval_eq a b f ctx (el.underTimelockFlags f) state.stack state.altStack
        (by simpa [callsBeforeExecution, big, active, weight] using h)
      unfold executeRuntimeElement
      simp only [big, ↓reduceIte, bind, Except.bind]
      split <;> first | rfl | (simp_all only)
  · unfold executeRuntimeElement
    simp only [big, ↓reduceIte, bind, Except.bind]
    split <;> first | rfl | (simp only [active]; rfl)

def stepCalls (a : CryptoOracle) (el : ScriptElement) (state : RuntimeState)
    (f : ScriptFlags) (ctx : TxContext) : List Call :=
  match chargeOperations el state f ctx with
  | .error _ => [] | .ok charged => callsBeforeExecution a el charged f ctx

theorem step_eq (a b : CryptoOracle) (el : ScriptElement) (state : RuntimeState)
    (f : ScriptFlags) (ctx : TxContext) (h : Agreement a b (stepCalls a el state f ctx)) :
    runtimeStep a el state f ctx = runtimeStep b el state f ctx := by
  simp only [runtimeStep_withoutScriptCode]
  cases charge : chargeOperations el state f ctx with
  | error => rfl
  | ok next =>
    simp only [Except.bind, runtimeInstruction, execution_eq a b el next f ctx
      (by simpa [stepCalls, charge] using h)]

/-- Source order and the reference oracle's answers select the calls. An
error stops the trace before the remaining instructions. -/
def calls (a : CryptoOracle) : Script → RuntimeState → ScriptFlags → TxContext → List Call
  | [], _, _, _ => []
  | el :: rest, state, f, ctx =>
    stepCalls a el state f ctx ++ match runtimeStep a el state f ctx with
      | .error _ => [] | .ok next => calls a rest next f ctx

theorem runtime_eq (a b : CryptoOracle) (script : Script) (state : RuntimeState)
    (f : ScriptFlags) (ctx : TxContext) (h : Agreement a b (calls a script state f ctx)) :
    evaluateRuntime a script state f ctx = evaluateRuntime b script state f ctx := by
  induction script generalizing state with
  | nil => rfl
  | cons el rest ih =>
    have same := step_eq a b el state f ctx (fun q mem => h q (by simp [calls, mem]))
    simp only [evaluateRuntime, ← same]
    cases run : runtimeStep a el state f ctx with
    | error => rfl
    | ok next => exact ih _ fun q mem => h q (by simp [calls, run, mem])

end LeanMiniscript.Script.ReachedOracle
