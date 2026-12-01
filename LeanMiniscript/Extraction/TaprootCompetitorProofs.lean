import LeanMiniscript.Extraction.NativeTransactionSpendProofs
import LeanMiniscript.Extraction.TaprootScriptPathProofs

namespace LeanMiniscript.Extraction.NativeTransaction.Spend

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Miniscript
open WitnessMaterial GeneratorEnvironment

def outputKey (s : Spend .tapscript) := s.spent[s.i]!.scriptPubKey.extract 2 34

private theorem outputShape (s : Spend .tapscript) :
    s.spent[s.i]!.scriptPubKey = ⟨#[0x51, 0x20]⟩ ++ s.outputKey ∧
    s.outputKey.size = 32 ∧ castToBool s.outputKey = true := by
  obtain ⟨output, _, _, pub, _, committed, truth⟩ := s.spend
  have width := (taprootCommitment_not_annex committed).1
  have key : s.outputKey = output := by
    unfold outputKey
    rw [pub]
    exact ByteArray.extract_append_eq_right rfl (by rw [width]; rfl)
  exact key.symm ▸ ⟨pub, width, truth⟩

private abbrev executor (s : Spend .tapscript) :=
  executeCoreScript s.f s.ctx (transactionSignatureOracle s.tx s.i s.spent[s.i]!.amount)

private abbrev checker (s : Spend .tapscript) :=
  checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr ⟨s.tx, s.spent, s.i, none, .keyPath⟩

private theorem dispatch (s : Spend .tapscript) (w : Witness) :
    verifyTransactionInput s.f s.tx s.spent s.i w = .ok () ↔
      verifyCoreWitnessProgram s.executor s.f w 1 s.outputKey false s.checker = .ok () := by
  obtain ⟨pub, width, truth⟩ := s.outputShape
  rw [verifyTransactionInput_eq_core]
  simp only [s.setup, s.emptySig]
  unfold coreVerifyScript verifyScriptWith
  rw [pub, verifyCoreScripts_taproot_eq _ _ _ _ _ _ width truth (by simp [s.witness])]
  cases verifyCoreWitnessProgram s.executor s.f w 1 s.outputKey false s.checker <;> simp [Except.mapError]

/-- Acceptance for a competing script path authenticates its own leaf and control
block, even when its script, control and optional annex all differ from the generator's.
A current leaf executes with this witness's annex and serialized budget. -/
theorem competingScriptPath_iff (s : Spend .tapscript) (other : Witness)
    (script control : ByteArray) (annex : Option ByteArray) (wire : ScriptPathAnnex control annex) :
    verifyTransactionInput s.f s.tx s.spent s.i (other ++ [script, control] ++ annex.toList) = .ok () ↔
      ∃ c, verifyTaprootControlBlock s.outputKey script control = .ok c ∧
        (if c.leafVersion = 0xc0 then
          executeCoreWitnessScript s.executor s.f (scriptPathRequest other script control annex c.leafHash) = .ok ()
        else s.f.discourageUpgradableTaprootVersion = false) := by
  rw [s.dispatch, verifyCoreWitnessProgram_scriptPath_eq _ _ _ _ _ _ _ _
    s.outputShape.2.1 (s.taproot rfl) wire]
  cases checked : verifyTaprootControlBlock s.outputKey script control with
  | error e => cases e <;> simp
  | ok c =>
    by_cases ver : c.leafVersion = 0xc0 <;> cases s.f.discourageUpgradableTaprootVersion <;> simp [ver]

/-- A singleton after annex removal requires the key-path signature for the same
transaction and output key, with the candidate's annex in the signing context. -/
theorem competingKeyPath_iff (s : Spend .tapscript) (sig : ByteArray) (annex : Option ByteArray)
    (tag : ∀ a ∈ annex, 0 < a.size ∧ a[0]! = 0x50) :
    verifyTransactionInput s.f s.tx s.spent s.i ([sig] ++ annex.toList) = .ok () ↔
      s.checker sig s.outputKey annex = .ok () := by
  rw [s.dispatch]
  have width := s.outputShape.2.1
  have enabled := s.taproot rfl
  cases annex with
  | none => simp [verifyCoreWitnessProgram, width, enabled]
  | some a =>
    obtain ⟨positive, byte⟩ := tag a rfl
    rw [getElem!_pos a 0 positive] at byte
    simp [verifyCoreWitnessProgram, width, enabled, positive, byte]

theorem emptyCompetitor_rejected (s : Spend .tapscript) :
    verifyTransactionInput s.f s.tx s.spent s.i [] ≠ .ok () := by
  rw [ne_eq, s.dispatch]
  simp [verifyCoreWitnessProgram, s.outputShape.2.1, s.taproot rfl, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- For any successful sighash mode, adding a tagged annex changes the signing
preimage even before hashing. Its serialized vector contributes one SHA256 digest. -/
theorem annexMessage_size {ctx : TaprootSigHashContext} {mode : UInt8} {annex plain tagged : ByteArray}
    (withoutAnnex : taprootSignatureMessage { ctx with annex := none } mode = .ok plain)
    (withAnnex : taprootSignatureMessage { ctx with annex := some annex } mode = .ok tagged) :
    tagged.size = plain.size + 32 := by
  cases modeOk : validTaprootHashType mode
  · simp [taprootSignatureMessage, modeOk, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at withoutAnnex
  simp only [taprootSignatureMessage, modeOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at withoutAnnex withAnnex
  cases h : validateTaprootContext { ctx with annex := none } <;> simp only [h, reduceCtorEq] at withoutAnnex
  cases k : validateTaprootContext { ctx with annex := some annex } <;> simp only [k, reduceCtorEq] at withAnnex
  cases single : (taprootOutputType mode == 3 && decide (ctx.inputIndex ≥ ctx.transaction.outputs.size)) <;>
    simp_all only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Except.ok.injEq]
  subst plain tagged
  have byteSize (b : UInt8) : (ByteArray.mk #[b]).size = 1 := rfl
  simp only [ByteArray.size_append, ByteArray.size_empty, byteSize, sha256_size]
  omega

/-- At the generated leaf with no annex, any accepted third-party arguments are
the generated arguments. Acceptance authenticates the competitor's control block;
its bytes, Merkle path and contribution to the validation budget may differ. -/
theorem uniqueAtLeaf (s : Spend .tapscript) {args other : Witness} (control : ByteArray)
    (gen : satisfyFinal s.sane.checked.fragment s.env = some args)
    (knowledge : ThirdPartyKnowledge s.oracle s.env.txCtx s.sane.checked.fragment args other)
    (slots : slotCheck s.oracle s.env s.sane.checked.fragment args = true)
    (current : control[0]! &&& 0xfe = 0xc0)
    (accepted : verifyTransactionInput s.f s.tx s.spent s.i (other ++ [s.bytes, control]) = .ok ()) :
    other = args := by
  have wire : ScriptPathAnnex control none := by
    rintro ⟨_, tag⟩
    rw [tag] at current
    exact (by decide : (0x50 : UInt8) &&& 0xfe ≠ 0xc0) current
  obtain ⟨c, verified, _⟩ := (s.competingScriptPath_iff other s.bytes control none wire).mp
    (by simpa only [Option.toList, List.append_nil] using accepted)
  obtain ⟨_, version, hash⟩ := taprootCommitment_shape verified
  have ver := version.symm.trans current
  have commitment : verifyTaprootControlBlock s.outputKey s.bytes control =
      .ok ⟨0xc0, tapleafHash s.bytes 0xc0, c.merkleRoot⟩ := by
    rw [verified]
    cases c with
    | mk v h root =>
      change v = 0xc0 at ver
      change h = tapleafHash s.bytes v at hash
      subst v h
      rfl
  let alternate : Spend .tapscript := { s with
    suffix := [s.bytes, control]
    spend := ⟨s.outputKey, control, c.merkleRoot, s.outputShape.1, rfl, commitment, s.outputShape.2.2⟩ }
  exact alternate.unique gen knowledge slots (by intro h; cases h) accepted

end LeanMiniscript.Extraction.NativeTransaction.Spend
