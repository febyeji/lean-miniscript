import LeanMiniscript.Extraction.WitnessProgramJudgment

namespace LeanMiniscript.Extraction.VerifyBoundary

open LeanMiniscript.Script

private def selectProgram (f : CoreVerificationFlags) (wire : List ByteArray)
    (sig bytes : ByteArray) (wrapped : Bool) (s : Stack) : Rule :=
  match if f.witness then program? bytes else none with
  | none => finish f wire s
  | some (version, p) =>
    if wrapped then
      if sig = directPush bytes then .witness version p true else .done (.error .witnessMalleatedP2SH)
    else if sig.size = 0 then .witness version p false else .done (.error .witnessMalleated)

private theorem select_eq (f wire sig bytes wrapped s) :
    dispatch f wire sig bytes wrapped s = selectProgram f wire sig bytes wrapped s := by
  simp only [dispatch, selectProgram, program_eq]
  cases f.witness with
  | false => rfl
  | true =>
    cases h : program? bytes with
    | none => rfl
    | some vp =>
      cases vp
      have ne (a b : ByteArray) : (a != b) = true ↔ a ≠ b := by
        change (a.data != b.data) = true ↔ _
        rw [bne_iff_ne]
        exact not_congr ⟨ByteArray.ext, congrArg ByteArray.data⟩
      simp [wrapped_push_eq h, ne]

/-- The scriptSig and scriptPubKey stages save the pre-output stack for a
P2SH redemption. A recognized witness can enter exactly one program action. -/
noncomputable def byteRules (f : CoreVerificationFlags) (sig pub : ByteArray)
    (wire : List ByteArray) : Rule := by
  classical
  exact if f.sigPushOnly ∧ ¬Pushes sig 0 then .done (.error .sigPushOnly)
    else .eval { scriptBytes := sig } fun saved =>
      .eval { scriptBytes := pub, stack := saved } fun initial =>
        if !truth initial then .done (.error (.script .evalFalse))
        else if f.p2sh ∧ PayToScriptHash pub then
          if ¬Pushes sig 0 then .done (.error .sigPushOnly)
          else match saved with
            | [] => .done (.error (.script .evalFalse))
            | redeem :: args => .eval { scriptBytes := redeem, stack := args } fun s =>
              if truth s then selectProgram f wire sig redeem true s else .done (.error (.script .evalFalse))
        else selectProgram f wire sig pub false initial

private theorem rules_eq (f sig pub wire) : rules f sig pub wire = byteRules f sig pub wire := by
  classical
  unfold rules byteRules
  delta afterOutput
  simp [select_eq, ← pushOnly_iff, ← p2sh_iff]
  split <;> first | rfl | (congr 1; funext saved; cases saved <;> rfl)

/-- The last rule consumes the witness-program judgment for this exact wire
witness. Script failures short-circuit before invoking their continuation. -/
inductive Decides (exec : CoreScriptExecutor) (key : CoreKeyPathChecker) (f : CoreVerificationFlags)
    (wire : List ByteArray) : Rule → Verdict → Prop where
  | done (v) : Decides exec key f wire (.done v) v
  | failed {req next e} (run : exec req = .error e) :
      Decides exec key f wire (.eval req next) (.error e)
  | continued {req next s v} (run : exec req = .ok s) (rest : Decides exec key f wire (next s) v) :
      Decides exec key f wire (.eval req next) v
  | witness {version p wrapped v} (path : ProgramJudges exec key f (programAction f wire version p wrapped) v) :
      Decides exec key f wire (.witness version p wrapped) v

private theorem judges_decides {exec key f wire rule v} :
    Judges exec (fun w version p wrapped => verifyCoreWitnessProgram exec f w version p wrapped key)
        wire rule v ↔ Decides exec key f wire rule v := by
  constructor
  · intro h
    induction h with
    | done => exact .done _
    | failed run => exact .failed run
    | continued run _ ih => exact .continued run ih
    | witness run => exact .witness ((witnessProgram_iff ..).mp run)
  · intro h
    induction h with
    | done => exact .done _
    | failed run => exact .failed run
    | continued run _ ih => exact .continued run ih
    | witness path => exact .witness ((witnessProgram_iff ..).mpr path)

theorem core_decides (f : CoreVerificationFlags) (valid : f.Admissible) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (key : CoreKeyPathChecker)
    (sig pub : ByteArray) (wire : List ByteArray) (v : Verdict) :
    coreVerifyScript f ctx oracles key sig pub wire = v ↔
      Decides (executeCoreScript f ctx oracles) key f wire (byteRules f sig pub wire) v := by
  rw [coreVerifyScript_iff _ valid, RawJudgment, rules_eq, judges_decides]

theorem typed_decides (f : CoreVerificationFlags) (valid : f.Admissible) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (key : CoreKeyPathChecker)
    (sig pub : ByteArray) (wire : List ByteArray) (v : Verdict) :
    typedVerifyScript f ctx oracles key sig pub wire = v ↔
      Decides (executeCoreScript f ctx oracles) key f wire (byteRules f sig pub wire) v := by
  rw [← coreVerifyScript_eq_typedVerifyScript, core_decides _ valid]

/-- Native Taproot takes the direct 32-byte v1 program. This entry point
checks the output shape before constructing the input's signing context. -/
abbrev NativeTaproot (pub : ByteArray) : Prop :=
  pub.size = 34 ∧ pub[0]? = some 0x51 ∧ pub[1]? = some 0x20

open LeanMiniscript.Bitcoin in
theorem native_decides (f : CoreVerificationFlags) (valid : f.Admissible)
    (oracle : CryptoOracle) (tx : Transaction) (spent : Array TxOutput) (i : Nat)
    (sig pub : ByteArray) (wire : List ByteArray) (v : Verdict) :
    verifyNativeTaprootTransaction oracle f tx spent i sig pub wire = v ↔
      if NativeTaproot pub then
        match TxContext.fromTaproot ⟨tx, spent, i, none, .keyPath⟩ with
        | .error _ => v = .error (.script .schnorrSigHashType)
        | .ok ctx => Decides (executeCoreScript f ctx (fun _ _ => oracle))
            (checkNativeTaprootKeyPath oracle ⟨tx, spent, i, none, .keyPath⟩)
            f wire (byteRules f sig pub wire) v
      else v = .error .witnessProgramMismatch := by
  classical
  unfold verifyNativeTaprootTransaction
  by_cases width : pub.size = 34
  · have h0 : 0 < pub.size := by omega
    have h1 : 1 < pub.size := by omega
    by_cases shape : pub[0] = 0x51 ∧ pub[1] = 0x20
    · obtain ⟨op, len⟩ := shape
      simp [NativeTaproot, width, op, len, getElem!_pos, getElem?_pos]
      cases ctx : TxContext.fromTaproot ⟨tx, spent, i, none, .keyPath⟩ with
      | error => simp [Except.mapError, bind, Except.bind, eq_comm]
      | ok c => exact core_decides _ valid _ _ _ _ _ _ _
    · simp [NativeTaproot, width, getElem!_pos, getElem?_pos, shape,
        show pub[0] ≠ 0x51 ∨ pub[1] ≠ 0x20 by grind, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw, eq_comm (a := v)]
  · simp [NativeTaproot, width, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, eq_comm (a := v)]

end LeanMiniscript.Extraction.VerifyBoundary
