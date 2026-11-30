import LeanMiniscript.Extraction.TaprootTransaction
import LeanMiniscript.Bitcoin.TaprootControlBlockProofs
import LeanMiniscript.Extraction.TapscriptAcceptanceProofs

namespace LeanMiniscript.Extraction

open LeanMiniscript.Bitcoin LeanMiniscript.Script

private theorem native_header (output : ByteArray) (size : output.size = 32) :
    let pub := ByteArray.mk #[0x51, 0x20] ++ output
    pub.size = 34 ∧ pub[0]! = 0x51 ∧ pub[1]! = 0x20 := by
  dsimp only
  have width : (ByteArray.mk #[0x51, 0x20] ++ output).size = 34 := by
    rw [ByteArray.size_append, size]; rfl
  refine ⟨width, ?_, ?_⟩
  all_goals
    rw [getElem!_pos _ _ (by rw [width]; decide), ByteArray.getElem_append_left (by decide)]
    rfl

private theorem native_eq_core {oracle : CryptoOracle} {flags : CoreVerificationFlags}
    {tx spent index ctx output witness} (size : output.size = 32)
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok ctx) :
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) witness =
    coreVerifyScript flags ctx (fun _ _ => oracle)
      (checkNativeTaprootKeyPath oracle { transaction := tx, spentOutputs := spent, inputIndex := index })
      ByteArray.empty (⟨#[0x51, 0x20]⟩ ++ output) witness := by
  obtain ⟨width, first, second⟩ := native_header output size
  unfold verifyNativeTaprootTransaction
  rw [width, first, second]
  simp [context, Except.mapError, bind, Except.bind, coreVerifyScript, verifyScriptWith]

/-- At an active native P2TR output, all witness verdicts, including errors,
pass through the transaction verifier. -/
theorem verifyNativeTaprootTransaction_eq_witness {oracle : CryptoOracle} {flags : CoreVerificationFlags}
    {tx spent index ctx output witness} (size : output.size = 32) (truth : castToBool output = true)
    (enabled : (flags.witness || flags.cleanStack) = true)
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok ctx) :
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) witness =
    verifyCoreWitnessProgram (executeCoreScript flags ctx (fun _ _ => oracle)) flags witness 1 output false
      (checkNativeTaprootKeyPath oracle { transaction := tx, spentOutputs := spent, inputIndex := index }) := by
  rw [native_eq_core size context]
  unfold coreVerifyScript verifyScriptWith
  rw [verifyCoreScripts_taproot_eq _ _ _ _ _ _ size truth enabled]

/-- Exact key-path acceptance under WITNESS and TAPROOT. The optional annex
is the last wire item and contributes to the signature hash. -/
theorem verifyNativeTaprootTransaction_keyPath_iff
    (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (output signature : ByteArray) (annex : Option ByteArray)
    {ctx : TxContext}
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok ctx)
    (size : output.size = 32) (truth : castToBool output = true)
    (enabled : flags.witness = true) (taproot : flags.taproot = true)
    (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50) :
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) ([signature] ++ annex.toList) = .ok () ↔
    checkSchnorrSignatureEncoding signature = .ok () ∧
      ∃ digest, taprootSignatureHash { transaction := tx, spentOutputs := spent, inputIndex := index, annex }
          (if signature.size == 65 then signature[64]! else 0) = .ok digest ∧
        oracle.checkSchnorrSig (signature.extract 0 64) output digest = true := by
  let base : TaprootSigHashContext := { transaction := tx, spentOutputs := spent, inputIndex := index }
  let checker := checkNativeTaprootKeyPath oracle base
  let execute := executeCoreScript flags ctx (fun _ _ => oracle)
  have dispatch : verifyCoreWitnessProgram execute flags ([signature] ++ annex.toList) 1 output false
      checker = checker signature output annex := by
    cases annex with
    | none => simp [verifyCoreWitnessProgram, size, taproot]
    | some a =>
      obtain ⟨positive, byte⟩ := tag a rfl
      rw [getElem!_pos a 0 positive] at byte
      simp [verifyCoreWitnessProgram, size, taproot, positive, byte]
  rw [verifyNativeTaprootTransaction_eq_witness size truth (by simp [enabled]) context, dispatch]
  simp only [checker, checkNativeTaprootKeyPath, base]
  cases encoding : checkSchnorrSignatureEncoding signature with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok u =>
    cases u
    cases hash : taprootSignatureHash { transaction := tx, spentOutputs := spent, inputIndex := index, annex }
        (if signature.size == 65 then signature[64]! else 0) with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok digest =>
      cases sig : oracle.checkSchnorrSig (signature.extract 0 64) output digest <;>
        simp [sig, Except.mapError, bind, Except.bind, pure, Except.pure,
          throw, throwThe, MonadExceptOf.throw]

/-- Acceptance of a committed version-0xc0 leaf at the transaction entry
point is equivalent to execution with the serialized witness's budget. -/
theorem verifyNativeTaprootTransaction_scriptPath_iff
    (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (output script control root : ByteArray)
    (arguments : List ByteArray) {ctx : TxContext}
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok ctx)
    (truth : castToBool output = true) (enabled : flags.witness = true)
    (taproot : flags.taproot = true)
    (commitment : verifyTaprootControlBlock output script control =
      .ok ⟨0xc0, tapleafHash script 0xc0, root⟩) :
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) (arguments ++ [script, control]) = .ok () ↔
    executeCoreWitnessScript (executeCoreScript flags ctx (fun _ _ => oracle)) flags
      (coreTaprootRequest arguments script control) = .ok () := by
  have size := (taprootCommitment_not_annex commitment).1
  rw [verifyNativeTaprootTransaction_eq_witness size truth (by simp [enabled]) context]
  exact ⟨verifyCoreWitnessProgram_scriptPath_inversion _ _ _ _ _ _ _ _ taproot commitment,
    verifyCoreWitnessProgram_scriptPath _ _ _ _ _ _ _ _ taproot commitment⟩

/-- Serialize the leaf's parity and Merkle path and verify the resulting spend
when the output bytes encode the corresponding tweaked point. -/
theorem verifyNativeTaprootTransaction_serialized_scriptPath
    (oracle : CryptoOracle) (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (internalKey output script : ByteArray)
    (path : List ByteArray) (point : Nat × Nat) (arguments : List ByteArray) {ctx : TxContext}
    (context : TxContext.fromTaproot { transaction := tx, spentOutputs := spent, inputIndex := index } =
      .ok ctx)
    (truth : castToBool output = true) (enabled : flags.witness = true) (taproot : flags.taproot = true)
    (depth : path.length ≤ 128) (sizes : ∀ hash ∈ path, hash.size = 32)
    (width : output.size = 32) (outputX : Secp256k1.decodeBE output = point.1)
    (tweaked : taprootTweakPoint internalKey
      (taggedHash "TapTweak" (internalKey ++ path.foldl tapbranchHash (tapleafHash script 0xc0))) =
      .ok point) :
    let control := path.foldl (· ++ ·)
      (ByteArray.mk #[if point.2 % 2 == 1 then 0xc1 else 0xc0] ++ internalKey)
    executeCoreWitnessScript (executeCoreScript flags ctx (fun _ _ => oracle)) flags
      (coreTaprootRequest arguments script control) = .ok () →
    verifyNativeTaprootTransaction oracle flags tx spent index ByteArray.empty
      (⟨#[0x51, 0x20]⟩ ++ output) (arguments ++ [script, control]) = .ok () :=
  (verifyNativeTaprootTransaction_scriptPath_iff _ _ _ _ _ _ _ _ _ _ context truth enabled taproot
    (verifyTaprootControlBlock_serialized _ _ _ _ _ depth sizes width outputX tweaked)).mpr

end LeanMiniscript.Extraction
