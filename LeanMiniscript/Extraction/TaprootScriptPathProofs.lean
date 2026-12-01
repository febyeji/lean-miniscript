import LeanMiniscript.Extraction.TaprootTransactionProofs
import LeanMiniscript.Extraction.TapscriptScanProofs

namespace LeanMiniscript.Extraction

open LeanMiniscript.Bitcoin LeanMiniscript.Script

/-- Wire framing for arguments, script, control, then an optional annex.
With no separate annex, a control beginning with 0x50 would itself be
removed as the annex. An empty control reaches commitment verification. -/
def ScriptPathAnnex (control : ByteArray) : Option ByteArray → Prop
  | none => ¬(0 < control.size ∧ control[0]! = 0x50)
  | some a => 0 < a.size ∧ a[0]! = 0x50

/-- Every wire witness fits the empty, key-path or script-path case. A
singleton is a signature even when its first byte is the annex tag. -/
theorem taprootWitness_cases (witness : List ByteArray) :
    witness = [] ∨
      (∃ (signature : ByteArray) (annex : Option ByteArray), witness = [signature] ++ annex.toList ∧
        ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50) ∨
      ∃ (args : List ByteArray) (script control : ByteArray) (annex : Option ByteArray),
        witness = args ++ [script, control] ++ annex.toList ∧ ScriptPathAnnex control annex := by
  generalize h : witness.reverse = reversed
  have restore : witness = reversed.reverse := by rw [← h, List.reverse_reverse]
  cases reversed with
  | nil => exact .inl restore
  | cons last tail =>
    cases tail with
    | nil => exact .inr (.inl ⟨last, none, by simpa using restore, by simp⟩)
    | cons next rest =>
      by_cases tag : 0 < last.size ∧ last[0]! = 0x50
      · cases rest with
        | nil => exact .inr (.inl ⟨next, some last, by simpa using restore, by simpa using tag⟩)
        | cons script arguments =>
          exact .inr (.inr ⟨arguments.reverse, script, next, some last,
            by simpa [List.append_assoc] using restore, tag⟩)
      · exact .inr (.inr ⟨rest.reverse, next, last, none, by simpa using restore, tag⟩)

/-- The execution request for a committed 0xc0 leaf, with its original
wire witness (including any annex) supplying the serialized weight. -/
def scriptPathRequest (args : List ByteArray) (script control : ByteArray)
    (annex : Option ByteArray) (leafHash : ByteArray) : CoreScriptExecutionRequest :=
  { scriptBytes := script, stack := args.reverse, sigVersion := .tapscript, annex,
    validationWeight := (serializeWitness (args ++ [script, control] ++ annex.toList)).size + 50,
    tapleafHash := some leafHash }

/-- Script-path dispatch for any executor, including a transaction-specific oracle family. -/
theorem verifyCoreWitnessProgram_scriptPath_eq
    (execute : CoreScriptExecutor) (flags : CoreVerificationFlags) (checker : CoreKeyPathChecker)
    (output script control : ByteArray) (args : List ByteArray) (annex : Option ByteArray)
    (width : output.size = 32) (taproot : flags.taproot = true) (wire : ScriptPathAnnex control annex) :
    verifyCoreWitnessProgram execute flags (args ++ [script, control] ++ annex.toList) 1 output false checker =
      match verifyTaprootControlBlock output script control with
      | .error .controlSize => .error .taprootWrongControlSize
      | .error _ => .error .witnessProgramMismatch
      | .ok c => if c.leafVersion = 0xc0 then
          executeCoreWitnessScript execute flags
            (scriptPathRequest args script control annex c.leafHash)
        else if flags.discourageUpgradableTaprootVersion then .error .discourageUpgradableTaprootVersion
        else .ok () := by
  cases annex
  case' none =>
    change ¬(0 < control.size ∧ control[0]! = 0x50) at wire
    simp [verifyCoreWitnessProgram, width, taproot, wire, List.reverse_append, scriptPathRequest,
      bind, Except.bind, Except.mapError, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  case' some a =>
    obtain ⟨positive, tag⟩ := wire
    rw [getElem!_pos a 0 positive] at tag
    simp [verifyCoreWitnessProgram, width, taproot, positive, tag, List.reverse_append, scriptPathRequest,
      bind, Except.bind, Except.mapError, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  all_goals
    cases verifyTaprootControlBlock output script control with
    | error e => cases e <;> rfl
    | ok c => by_cases leaf : c.leafVersion = 0xc0 <;> simp [leaf]

/-- Native script-path dispatch after witness activation. Control failures
precede all leaf handling. Future authenticated leaves consult the upgrade
flag, and only a 0xc0 leaf runs ExecuteWitnessScript. -/
theorem verifyNativeTaprootTransaction_scriptPath_eq
    (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (output script control : ByteArray)
    (args : List ByteArray) (annex : Option ByteArray) {ctx : TxContext}
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } = .ok ctx)
    (width : output.size = 32) (truth : castToBool output = true)
    (enabled : (flags.witness || flags.cleanStack) = true) (taproot : flags.taproot = true)
    (wire : ScriptPathAnnex control annex) :
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty (⟨#[0x51, 0x20]⟩ ++ output)
        (args ++ [script, control] ++ annex.toList) =
      match verifyTaprootControlBlock output script control with
      | .error .controlSize => .error .taprootWrongControlSize
      | .error _ => .error .witnessProgramMismatch
      | .ok c => if c.leafVersion = 0xc0 then
          executeCoreWitnessScript (executeCoreScript flags ctx (fun _ _ => oracle)) flags
            (scriptPathRequest args script control annex c.leafHash)
        else if flags.discourageUpgradableTaprootVersion then .error .discourageUpgradableTaprootVersion
        else .ok () := by
  rw [verifyNativeTaprootTransaction_eq_witness width truth enabled context]
  exact verifyCoreWitnessProgram_scriptPath_eq _ _ _ _ _ _ _ _ width taproot wire

/-- Execution after the scan reaches the end of the script. Initial stack
limits precede the script run, which must return a single truthy element. -/
def tapscriptExecutionAfterScan (execute : CoreScriptExecutor) (request : CoreScriptExecutionRequest) :
    Except CoreVerificationError Unit := do
  if request.stack.length > maxStackSize then throw (.script .stackSize)
  if request.stack.any (fun item => item.size > maxScriptElementSize) then throw (.script .pushSize)
  match ← execute request with
  | [top] => if castToBool top then return () else throw (.script .evalFalse)
  | _ => throw (.script .cleanStack)

/-- A decoded OP_SUCCESS decides the entire native 0xc0 spend under the
policy flag, before stack limits or signature checks. A preceding GetOp
error wins; reaching the end selects the bounded ordinary script run. -/
theorem verifyNativeTaprootTransaction_tapscript_scan
    (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (output script control : ByteArray)
    (args : List ByteArray) (annex : Option ByteArray) {ctx : TxContext}
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } = .ok ctx)
    (width : output.size = 32) (truth : castToBool output = true)
    (enabled : (flags.witness || flags.cleanStack) = true) (taproot : flags.taproot = true)
    (wire : ScriptPathAnnex control annex) {commitment : TaprootCommitment}
    (verified : verifyTaprootControlBlock output script control = .ok commitment)
    (leaf : commitment.leafVersion = 0xc0) {result} (scan : TapscriptScan script 0 result) :
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty (⟨#[0x51, 0x20]⟩ ++ output)
        (args ++ [script, control] ++ annex.toList) =
      match result with
      | .error e => .error e
      | .ok true => if flags.discourageOpSuccess then .error .discourageOpSuccess else .ok ()
      | .ok false => tapscriptExecutionAfterScan (executeCoreScript flags ctx (fun _ _ => oracle))
          (scriptPathRequest args script control annex commitment.leafHash) := by
  rw [verifyNativeTaprootTransaction_scriptPath_eq _ _ _ _ _ _ _ _ _ _ context width truth enabled taproot wire,
    verified]
  simp only [if_pos leaf]
  have bytes := (coreTapscriptHasOpSuccess_iff script result).mpr scan
  cases result with
  | error e => simp [executeCoreWitnessScript, scriptPathRequest, bytes, bind, Except.bind]
  | ok success =>
    cases success with
    | true => simp [executeCoreWitnessScript, scriptPathRequest, bytes, bind, Except.bind,
        pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    | false =>
      simp only [executeCoreWitnessScript, tapscriptExecutionAfterScan, scriptPathRequest, ↓reduceIte, bytes, bind, Except.bind,
        Bool.false_eq_true]
      rfl

end LeanMiniscript.Extraction
