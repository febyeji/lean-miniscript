import LeanMiniscript.Bitcoin.Bip143Proofs
import LeanMiniscript.Bitcoin.Bip341Proofs

namespace LeanMiniscript.Bitcoin.Sighash

/-! Sufficient conditions for two successful signing calls to agree.
The caller supplies the actual prevouts and signing context. -/

inductive Mode where
  | none
  | single
  | allACP
  | noneACP
  | singleACP

def Mode.byte : Mode → UInt8
  | .none => 2
  | .single => 3
  | .allACP => 0x81
  | .noneACP => 0x82
  | .singleACP => 0x83

/-- SINGLE follows the signing input to its new index. Witness v0 also
allows both lookups to miss. Taproot requires a corresponding output. -/
def Outputs (a b : Transaction) (i j : Nat) : Mode → Prop
  | .none | .noneACP => True
  | .single | .singleACP => a.outputs[i]? = b.outputs[j]?
  | .allACP => a.outputs = b.outputs

/-- Without ACP keep the ordered outpoints and signing index. Neither
NONE nor SINGLE commits to the other inputs' sequences in witness v0. -/
def V0Inputs (a b : Transaction) (i j : Nat) : Mode → Prop
  | .none | .single => i = j ∧
      a.inputs.toList.map TxInput.previousOutput = b.inputs.toList.map TxInput.previousOutput
  | .allACP | .noneACP | .singleACP => True

def ValidOutpoints (tx : Transaction) : Prop :=
  tx.inputs.any (fun input => input.previousOutput.txid.size != 32) = false

/-- With ACP the selected input can move, even across transactions of
different sizes. In SINGLE|ACP its output moves with it. -/
theorem witnessV0_invariant (m : Mode) (a b : Transaction) (i j : Nat)
    (input : TxInput) (scriptCode : ByteArray) (amount : UInt64)
    (va : ValidOutpoints a) (vb : ValidOutpoints b)
    (ia : a.inputs[i]? = some input) (ib : b.inputs[j]? = some input)
    (version : a.version = b.version) (lock : a.locktime = b.locktime)
    (ins : V0Inputs a b i j m) (outs : Outputs a b i j m) :
    ∃ digest, witnessV0SignatureHash a i scriptCode amount m.byte.toUInt32 = .ok digest ∧
      witnessV0SignatureHash b j scriptCode amount m.byte.toUInt32 = .ok digest := by
  rw [Bip143.witnessV0SignatureHash_eq, Bip143.witnessV0SignatureHash_eq]
  unfold ValidOutpoints at va vb
  have prev (h : a.inputs.toList.map TxInput.previousOutput =
      b.inputs.toList.map TxInput.previousOutput) :
      a.inputs.toList.map (fun x => serializeOutPoint x.previousOutput) =
      b.inputs.toList.map (fun x => serializeOutPoint x.previousOutput) := by
    simpa [Function.comp_def] using congrArg (List.map serializeOutPoint) h
  cases m <;> simp only [V0Inputs, Outputs] at ins outs
  case' none | single =>
    obtain ⟨rfl, h⟩ := ins
    have hp := prev h
  all_goals
    simp +decide only [Bip143.signatureMessage, Mode.byte, pure, Except.pure, Except.map,
      *, ↓reduceIte, Bool.false_eq_true]
    exact ⟨_, rfl, rfl⟩

/-- Without ACP, preserve all inputs (including sequences), their spent
outputs and the index. ACP needs just the signed input and its prevout. -/
def KeyInputs (a b : TaprootSigHashContext) : Mode → Prop
  | .none | .single => a.inputIndex = b.inputIndex ∧
      a.transaction.inputs = b.transaction.inputs ∧ a.spentOutputs = b.spentOutputs
  | .allACP | .noneACP | .singleACP =>
      a.transaction.inputs[a.inputIndex]! = b.transaction.inputs[b.inputIndex]! ∧
      a.spentOutputs[a.inputIndex]! = b.spentOutputs[b.inputIndex]!

/-- Context validation includes input bounds, aligned spent outputs,
outpoint widths and annex shape even when ANYONECANPAY is set. -/
theorem keyPath_invariant (m : Mode) (a b : TaprootSigHashContext)
    (va : validateTaprootContext a = .ok ()) (vb : validateTaprootContext b = .ok ())
    (pa : a.spendPath = .keyPath) (pb : b.spendPath = .keyPath) (annex : a.annex = b.annex)
    (version : a.transaction.version = b.transaction.version)
    (lock : a.transaction.locktime = b.transaction.locktime)
    (ins : KeyInputs a b m)
    (outs : Outputs a.transaction b.transaction a.inputIndex b.inputIndex m)
    (present : taprootOutputType m.byte = 3 → a.inputIndex < a.transaction.outputs.size) :
    ∃ msg, taprootSignatureMessage a m.byte = .ok msg ∧
      taprootSignatureMessage b m.byte = .ok msg ∧
      taprootSignatureHash a m.byte = .ok (taggedHash "TapSighash" msg) ∧
      taprootSignatureHash b m.byte = .ok (taggedHash "TapSighash" msg) := by
  rw [Bip341.taprootSignatureMessage_eq, Bip341.taprootSignatureMessage_eq,
    Bip341.taprootSignatureHash_eq, Bip341.taprootSignatureHash_eq]
  suffices ∃ msg, Bip341.signatureMessage a m.byte = .ok msg ∧
      Bip341.signatureMessage b m.byte = .ok msg by
    obtain ⟨msg, ha, hb⟩ := this
    exact ⟨msg, ha, hb, by rw [ha]; rfl, by rw [hb]; rfl⟩
  cases m <;> simp only [KeyInputs, Outputs] at ins outs
  all_goals unfold Bip341.signatureMessage
  case' single | singleACP =>
    have ha := Array.getElem?_eq_getElem (present (by decide))
    have hb := outs.symm.trans ha
    simp only [ha, hb]
  all_goals
    simp +decide only [Mode.byte, bind, Except.bind, pure, Except.pure, *, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩

/-- Changing just another nSequence leaves witness-v0 SINGLE unchanged,
including the case where its output is absent. -/
theorem witnessV0_single_other_sequence (tx : Transaction) (i k : Nat)
    (sequence : UInt32) (scriptCode : ByteArray) (amount : UInt64)
    (valid : ValidOutpoints tx) (hi : i < tx.inputs.size) (hk : k < tx.inputs.size)
    (other : k ≠ i) :
    let tx' := { tx with inputs := tx.inputs.set k { tx.inputs[k] with sequence } }
    ∃ digest, witnessV0SignatureHash tx i scriptCode amount 3 = .ok digest ∧
      witnessV0SignatureHash tx' i scriptCode amount 3 = .ok digest := by
  intro tx'
  refine witnessV0_invariant .single tx tx' i i tx.inputs[i] scriptCode amount valid ?_
    (Array.getElem?_eq_getElem hi) ?_ rfl rfl ⟨rfl, ?_⟩ rfl
  · rw [ValidOutpoints, Array.any_eq_false] at valid ⊢
    intro n hn
    simp only [tx', Array.getElem_set]
    have hn' : n < tx.inputs.size := by simpa [tx'] using hn
    split
    · exact valid k hk
    · exact valid n hn'
  · simp [tx', other, hi]
  · apply List.ext_getElem
    · simp [tx']
    · intro n hn hn'
      simp only [List.getElem_map, Array.getElem_toList, tx', Array.getElem_set]
      split <;> subst_vars <;> rfl

open SighashFields

/-- In key-path SINGLE without ACP, sha_sequences covers *all* inputs.
No injectivity of SHA256 or of the tagged hash is assumed. -/
theorem keyPath_single_message (ctx : TaprootSigHashContext) (output : TxOutput)
    (valid : validateTaprootContext ctx = .ok ()) (key : ctx.spendPath = .keyPath)
    (present : ctx.transaction.outputs[ctx.inputIndex]? = some output) :
    let tx := ctx.transaction
    taprootSignatureMessage ctx 3 = .ok (concat ([
      ⟨#[0, 3]⟩, uintLE 4 tx.version.toNat, uintLE 4 tx.locktime.toNat,
      hashPrevouts tx, hashAmounts ctx.spentOutputs, hashScriptPubKeys ctx.spentOutputs,
      hashSequences tx, ⟨#[if ctx.annex.isSome then 1 else 0]⟩, uintLE 4 ctx.inputIndex] ++
      ctx.annex.toList.map (fun a => LeanHash160.SHA256.hash (serializeByteVector a)) ++
      [LeanHash160.SHA256.hash (serializeTxOutput output)])) := by
  rw [Bip341.taprootSignatureMessage_eq]
  simp +decide only [Bip341.signatureMessage, valid, key, present, bind, Except.bind,
    pure, Except.pure, ↓reduceIte, hashPrevouts, hashAmounts, hashScriptPubKeys,
    hashSequences, foldFields]
  cases ctx.annex <;> rfl

end LeanMiniscript.Bitcoin.Sighash
