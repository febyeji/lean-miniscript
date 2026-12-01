import LeanMiniscript.Extraction.BoundaryByteProofs
import LeanMiniscript.Bitcoin.Sha256Proofs

namespace LeanMiniscript.Extraction.VerifyBoundary

open LeanMiniscript.Bitcoin LeanMiniscript.Script

inductive ProgramAction where
  | done (verdict : Verdict)
  | key (signature output : ByteArray) (annex : Option ByteArray)
  | script (request : CoreScriptExecutionRequest)

private def clean : Stack → Verdict
  | [top] => if castToBool top then .ok () else .error (.script .evalFalse)
  | _ => .error (.script .cleanStack)

private def boundedRun (exec : CoreScriptExecutor) (req : CoreScriptExecutionRequest) : Verdict :=
  if req.stack.any (fun b => b.size > 520) then .error (.script .pushSize)
  else (exec req).bind clean

private def afterScan (f : CoreVerificationFlags) (exec : CoreScriptExecutor)
    (req : CoreScriptExecutionRequest) : Except CoreVerificationError Bool → Verdict
  | .error e => .error e
  | .ok true => if f.discourageOpSuccess then .error .discourageOpSuccess else .ok ()
  | .ok false => if req.stack.length > 1000 then .error (.script .stackSize) else boundedRun exec req

/-- A tapscript scan may decide the verdict before the stack is inspected. -/
def ProgramJudges (exec : CoreScriptExecutor) (key : CoreKeyPathChecker)
    (f : CoreVerificationFlags) : ProgramAction → Verdict → Prop
  | .done v, result => v = result
  | .key sig out annex, result => key sig out annex = result
  | .script req, result =>
    if req.sigVersion = .tapscript then
      ∃ scan, TapscriptScan req.scriptBytes 0 scan ∧ afterScan f exec req scan = result
    else boundedRun exec req = result

private def actionResult (exec : CoreScriptExecutor) (key : CoreKeyPathChecker)
    (f : CoreVerificationFlags) : ProgramAction → Verdict
  | .done v => v
  | .key sig out annex => key sig out annex
  | .script req => executeCoreWitnessScript exec f req

private theorem run_eq (exec : CoreScriptExecutor) (key : CoreKeyPathChecker)
    (f : CoreVerificationFlags) (a : ProgramAction) (v : Verdict) :
    actionResult exec key f a = v ↔ ProgramJudges exec key f a v := by
  cases a with
  | done | key => rfl
  | script req =>
    simp only [ProgramJudges, actionResult]
    by_cases tap : req.sigVersion = .tapscript
    · simp only [if_pos tap, ← coreTapscriptHasOpSuccess_iff, exists_eq_left']
      cases scan : coreTapscriptHasOpSuccess req.scriptBytes with
      | error => simp [executeCoreWitnessScript, tap, scan, afterScan, bind, Except.bind]
      | ok b =>
        cases b with
        | true =>
          cases policy : f.discourageOpSuccess <;>
            simp [executeCoreWitnessScript, tap, scan, policy, afterScan, bind, Except.bind,
              pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        | false =>
          simp only [executeCoreWitnessScript, tap, scan, ↓reduceIte,
            afterScan, boundedRun, bind, Except.bind, Bool.false_eq_true]
          rfl
    · simp only [executeCoreWitnessScript, tap, boundedRun]
      rfl

private def upgrade (discourage : Bool) (err : CoreVerificationError) : ProgramAction :=
  .done (if discourage then .error err else .ok ())

/-- BIP341 dispatch after removing the annex. The commitment is checked
before the leaf version can choose execution or the future-leaf rule. -/
private def tapSpend (f : CoreVerificationFlags) (out : ByteArray) (weight : Nat)
    (annex : Option ByteArray) : List ByteArray → ProgramAction
  | [] => .done (.error .witnessProgramWitnessEmpty)
  | [sig] => .key sig out annex
  | control :: script :: args =>
    match verifyTaprootControlBlock out script control with
    | .error .controlSize => .done (.error .taprootWrongControlSize)
    | .error _ => .done (.error .witnessProgramMismatch)
    | .ok c =>
      if c.leafVersion = 0xc0 then .script {
        scriptBytes := script, stack := args, sigVersion := .tapscript,
        validationWeight := weight, annex, tapleafHash := some c.leafHash }
      else upgrade f.discourageUpgradableTaprootVersion .discourageUpgradableTaprootVersion

private def tapAction (f : CoreVerificationFlags) (out : ByteArray) (wire : List ByteArray) :
    ProgramAction :=
  if f.taproot then
    let spend := tapSpend f out ((serializeWitness wire).size + 50)
    match wire.reverse with
    | last :: next :: tail =>
      if 0 < last.size ∧ last[0]! = 0x50 then spend (some last) (next :: tail)
      else spend none (last :: next :: tail)
    | xs => spend none xs
  else .done (.ok ())

/-- The first witness error or the one cryptographic/script request left by
BIP141, BIP341 and the native pay-to-anchor exception. -/
def programAction (f : CoreVerificationFlags) (wire : List ByteArray) (version : Nat)
    (p : ByteArray) (wrapped : Bool) : ProgramAction :=
  match version with
  | 0 =>
    if p.size = 20 then
      match wire with
      | [sig, pub] => .script { scriptBytes := ⟨#[0x76, 0xa9, 0x14]⟩ ++ p ++ ⟨#[0x88, 0xac]⟩,
                                stack := [pub, sig], sigVersion := .witnessV0 }
      | _ => .done (.error .witnessProgramMismatch)
    else if p.size = 32 then
      match wire.reverse with
      | [] => .done (.error .witnessProgramWitnessEmpty)
      | script :: args =>
        if Sha256.digest script = p then
          .script { scriptBytes := script, stack := args, sigVersion := .witnessV0 }
        else .done (.error .witnessProgramMismatch)
    else .done (.error .witnessProgramWrongLength)
  | 1 =>
    if !wrapped && p.size == 32 then tapAction f p wire
    else if !wrapped && p.data == #[0x4e, 0x73] then .done (.ok ())
    else upgrade f.discourageUpgradableWitnessProgram .discourageUpgradableWitnessProgram
  | _ + 2 => upgrade f.discourageUpgradableWitnessProgram .discourageUpgradableWitnessProgram

private theorem tapSpend_eq (exec : CoreScriptExecutor) (key : CoreKeyPathChecker)
    (f : CoreVerificationFlags) (out : ByteArray) (weight : Nat) (annex : Option ByteArray)
    (args : List ByteArray) :
    (match args with
      | [] => .error .witnessProgramWitnessEmpty
      | [sig] => key sig out annex
      | ctrl :: script :: stack => do
        let c ← (verifyTaprootControlBlock out script ctrl).mapError (fun e =>
          match e with | .controlSize => .taprootWrongControlSize | _ => .witnessProgramMismatch)
        if c.leafVersion = 0xc0 then
          executeCoreWitnessScript exec f {
            scriptBytes := script, stack, sigVersion := .tapscript, validationWeight := weight,
            annex, tapleafHash := some c.leafHash, leafVersion := c.leafVersion }
        else if f.discourageUpgradableTaprootVersion then throw .discourageUpgradableTaprootVersion
        else return ()) = actionResult exec key f (tapSpend f out weight annex args) := by
  match args with
  | [] | [_] => rfl
  | ctrl :: script :: stack =>
    cases h : verifyTaprootControlBlock out script ctrl with
    | error e => cases e <;> simp [h, tapSpend, actionResult, Except.mapError, bind, Except.bind]
    | ok c =>
      by_cases leaf : c.leafVersion = 0xc0
      · simp [h, tapSpend, actionResult, leaf, Except.mapError, bind, Except.bind]
      · cases policy : f.discourageUpgradableTaprootVersion <;>
          simp [h, tapSpend, actionResult, leaf, policy, upgrade, Except.mapError, bind, Except.bind,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem tapAction_eq (exec : CoreScriptExecutor) (key : CoreKeyPathChecker)
    (f : CoreVerificationFlags) (out : ByteArray) (wire : List ByteArray) (width : out.size = 32) :
    verifyCoreWitnessProgram exec f wire 1 out false key = actionResult exec key f (tapAction f out wire) := by
  cases active : f.taproot with
  | false => simp [verifyCoreWitnessProgram, width, active, tapAction, actionResult, pure, Except.pure]
  | true =>
    simp only [verifyCoreWitnessProgram, tapAction, width, active, ↓reduceIte,
      Bool.not_true, Bool.not_false, Bool.and_self, decide_true, Bool.false_eq_true,
      Nat.reduceEqDiff]
    cases wire.reverse with
    | nil => rfl
    | cons last tail =>
      cases tail with
      | nil => rfl
      | cons next rest =>
        by_cases tag : 0 < last.size ∧ last[0]! = 0x50
        · obtain ⟨pos, byte⟩ := tag
          rw [getElem!_pos last 0 pos] at byte
          simp [pos, byte]
          exact tapSpend_eq exec key f out _ (some last) (next :: rest)
        · simp [tag]
          exact tapSpend_eq exec key f out _ none (last :: next :: rest)

/-- Every wire program, including malformed v0 widths, wrapped v1,
future versions and native P2A, has precisely its rule's verdict. -/
theorem witnessProgram_iff (exec : CoreScriptExecutor) (key : CoreKeyPathChecker)
    (f : CoreVerificationFlags) (wire : List ByteArray) (v : Nat) (p : ByteArray)
    (wrapped : Bool) (result : Verdict) :
    verifyCoreWitnessProgram exec f wire v p wrapped key = result ↔
      ProgramJudges exec key f (programAction f wire v p wrapped) result := by
  rw [← run_eq]
  suffices h : verifyCoreWitnessProgram exec f wire v p wrapped key =
      actionResult exec key f (programAction f wire v p wrapped) by rw [h]
  match v with
  | 0 =>
    by_cases w20 : p.size = 20
    · match wire with
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
        simp [verifyCoreWitnessProgram, programAction, w20, actionResult, List.reverse_cons,
          throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · by_cases w32 : p.size = 32
      · cases h : wire.reverse with
        | nil => simp [verifyCoreWitnessProgram, programAction, w32, h, actionResult,
                     throw, throwThe, MonadExceptOf.throw]
        | cons script args =>
          by_cases hash : Sha256.digest script = p
          · simp [verifyCoreWitnessProgram, programAction, w32, h, Sha256.hash_eq, hash, actionResult]
          · have ne : (Sha256.digest script).data ≠ p.data := fun eq => hash (ByteArray.ext eq)
            simp [verifyCoreWitnessProgram, programAction, w32, h, Sha256.hash_eq, hash, ne, actionResult,
              throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      · simp [verifyCoreWitnessProgram, programAction, w20, w32, actionResult, throw, throwThe, MonadExceptOf.throw]
  | 1 =>
    cases wrapped with
    | true => cases h : f.discourageUpgradableWitnessProgram <;>
        simp [verifyCoreWitnessProgram, programAction, actionResult, upgrade, h, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw]
    | false =>
      by_cases w32 : p.size = 32
      · simpa [programAction, w32] using tapAction_eq exec key f p wire w32
      · by_cases anchor : p.data = #[0x4e, 0x73] <;> cases h : f.discourageUpgradableWitnessProgram <;>
          simp [verifyCoreWitnessProgram, programAction, actionResult, upgrade, h, w32, anchor,
            pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  | v + 2 =>
    cases h : f.discourageUpgradableWitnessProgram <;>
      simp [verifyCoreWitnessProgram, programAction, actionResult, upgrade, h, pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]

end LeanMiniscript.Extraction.VerifyBoundary
