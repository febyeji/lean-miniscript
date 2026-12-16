import LeanMiniscript.Psbt.FieldsProofs
import LeanMiniscript.Psbt.FinalizerBoundsProofs

namespace LeanMiniscript.Psbt.WitnessObservation

open LeanMiniscript.Bitcoin LeanMiniscript.Miniscript LeanMiniscript.Script

private theorem select_signed (xs ys : Witness) :
    CandidateResult.select (.usable xs true) (.usable ys true) =
      if xs.candidateCost ≤ ys.candidateCost then .usable xs true else .usable ys true := by
  change CandidateResult.candidate (if xs.candidateCost ≤ ys.candidateCost then
    { witness := xs, hasSig := true } else { witness := ys, hasSig := true }) = _
  split <;> rfl

/-- The third key can replace the more expensive of the first two only
when it strictly reduces the cost of the two-signature row. -/
theorem multi_two_of_three {env : SatEnv} {a b c : PubKey} {x y z : ByteArray}
    (first : env.signatureFor a = some x) (second : env.signatureFor b = some y)
    (third : env.signatureFor c = none ∨ env.signatureFor c = some z)
    (xz : (serializeByteVector x).size ≤ (serializeByteVector z).size)
    (yz : (serializeByteVector y).size ≤ (serializeByteVector z).size) :
    satisfyFinal (.multi 2 [a, b, c]) env = some [falseElement, x, y] := by
  rw [satisfyFinal, satisfactionCandidates]
  have valid : ¬ (2 = 0 ∨ [a, b, c].length < 2 ∨ maxPubKeysPerMultiSig < [a, b, c].length) :=
    by simp [maxPubKeysPerMultiSig]
  rcases third with absent | present
  · simp only [legacyMultiCandidates, if_neg valid, List.map_cons, List.map_nil,
      legacyMultiKeyChoice, first, second, absent]
    rfl
  simp only [legacyMultiCandidates, if_neg valid, List.map_cons, List.map_nil,
    legacyMultiKeyChoice, first, second, present]
  -- Before reversing into wire order the DP compares [y,x] with [z,best(x,y)].
  change (Miniscript.finalizeLegacyMulti (CandidateResult.select (.usable [y, x] true)
    ((CandidateResult.select (.usable [x] true) (.usable [y] true)).combine
      (.usable [z] true)))).finalWitness? = _
  rw [select_signed [x]]
  split
  · change (Miniscript.finalizeLegacyMulti (CandidateResult.select (.usable [y, x] true)
      (.usable [z, x] true))).finalWitness? = _
    rw [select_signed, if_pos (by simp [Witness.candidateCost, yz])]
    rfl
  · change (Miniscript.finalizeLegacyMulti (CandidateResult.select (.usable [y, x] true)
      (.usable [z, y] true))).finalWitness? = _
    rw [select_signed, if_pos (by simp [Witness.candidateCost]; omega)]
    rfl

/-- One native P2WSH input in a v0 PSBT. The two runs share every byte
except for the optional third partial-signature record. -/
structure Spend where
  global : KeyValueMap
  outputs : List KeyValueMap
  utxo : ByteArray
  a : PubKey
  b : PubKey
  c : PubKey
  x : ByteArray
  y : ByteArray
  z : ByteArray
  script : ByteArray

namespace Spend

def descriptor (s : Spend) : OutputDescriptor := .wsh (.core (.multi 2 [s.a, s.b, s.c]))

def signatures (s : Spend) (extra : Bool) : List (ByteArray × ByteArray) :=
  [(s.a.bytes, s.x), (s.b.bytes, s.y)] ++ if extra then [(s.c.bytes, s.z)] else []

def prevout (s : Spend) : Record := ⟨recordKey KeyType.inWitnessUtxo, s.utxo⟩

def records (s : Spend) (extra : Bool) : KeyValueMap :=
  s.prevout :: (s.signatures extra).map fun (key, sig) =>
    ⟨recordKey KeyType.inPartialSig key, sig⟩

def pending (s : Spend) (extra : Bool) : Psbt :=
  ⟨s.global, [s.records extra], s.outputs⟩

def witness (s : Spend) : Witness := [falseElement, s.x, s.y, s.script]

def published (s : Spend) : Psbt :=
  ⟨s.global, [[s.prevout, ⟨recordKey KeyType.inFinalScriptWitness, serializeWitness s.witness⟩]],
    s.outputs⟩

def fields (s : Spend) (spent : TxOutput) (extra : Bool) : InputFields :=
  { witnessUtxo := some spent, partialSigs := s.signatures extra }

end Spend

/-- Input decoding, descriptor and verification checks for the fixed spend.
All three signatures pass the default BIP143/ECDSA filter. The script
verifier is required only for the explicit first-pair stack. -/
structure Checks (s : Spend) where
  global : GlobalFields
  outputs : List OutputFields
  tx : Transaction
  txin : TxInput
  spent : TxOutput
  compiled : CompiledDescriptor
  sane : SaneFragment .p2wsh
  readGlobal : decodeGlobal s.global = .ok global
  version : global.psbtVersion = 0
  counts : global.counts = (1, s.outputs.length)
  unsigned : global.unsignedTx = some tx
  hasInput : tx.inputs[0]? = some txin
  readOutputs : s.outputs.mapM (decodeOutput 0) = .ok outputs
  readUtxo : inputStep 0 {} s.prevout = .ok { witnessUtxo := some spent }
  readInput : ∀ extra, decodeInput 0 (s.records extra) = .ok (s.fields spent extra)
  compile : compileDescriptor s.descriptor = .ok compiled
  program : spent.scriptPubKey = compiled.scriptPubKey
  native : compiled.redeemScript = none
  script : compiled.witnessScript = some s.script
  check : checkSane .p2wsh (.multi 2 [s.a, s.b, s.c]) = .ok sane
  fragment : sane.checked.fragment = .multi 2 [s.a, s.b, s.c]
  ab : (s.a.bytes == s.b.bytes) = false
  ac : (s.a.bytes == s.c.bytes) = false
  bc : (s.b.bytes == s.c.bytes) = false
  first : witnessV0Accept {} tx 0 s.script spent.amount s.a.bytes s.x = true
  second : witnessV0Accept {} tx 0 s.script spent.amount s.b.bytes s.y = true
  third : witnessV0Accept {} tx 0 s.script spent.amount s.c.bytes s.z = true
  verified : verifyWitnessV0Final {} tx 0 compiled { witness := s.witness } spent.amount = .ok ()
  fits : FinalInput.WitnessFits { witness := s.witness }

variable {s : Spend}

private theorem lookup (h : Checks s) (extra : Bool) (key : PubKey) :
    (witnessV0Env {} h.tx 0 (s.fields h.spent extra) s.script h.spent.amount).signatureFor key =
      (((s.signatures extra).find? (fun e => e.1 == key.bytes)).map Prod.snd).filter
        (witnessV0Accept {} h.tx 0 s.script h.spent.amount key.bytes) := by
  rfl

private theorem bytes_refl (x : ByteArray) : (x == x) = true :=
  show (x.data == x.data) = true from BEq.rfl

private theorem arguments (h : Checks s) (extra : Bool)
    (xz : (serializeByteVector s.x).size ≤ (serializeByteVector s.z).size)
    (yz : (serializeByteVector s.y).size ≤ (serializeByteVector s.z).size) :
    satisfyFinal h.sane.checked.fragment
      (witnessV0Env {} h.tx 0 (s.fields h.spent extra) s.script h.spent.amount) =
        some [falseElement, s.x, s.y] := by
  rw [h.fragment]
  apply multi_two_of_three _ _ _ xz yz
  · simp [lookup, Spend.signatures, h.first, bytes_refl]
  · simp [lookup, Spend.signatures, h.ab, h.second, bytes_refl]
  · cases extra
    · left; simp [lookup, Spend.signatures, h.ac, h.bc]
    · right; simp [lookup, Spend.signatures, h.ac, h.bc, h.third, bytes_refl]

private def decoded (h : Checks s) (input : InputFields) : DecodedPsbt :=
  ⟨h.global, [input], h.outputs⟩

private theorem decode_one (h : Checks s) {map : KeyValueMap} {input : InputFields}
    (read : decodeInput 0 map = .ok input) :
    Psbt.decode ⟨s.global, [map], s.outputs⟩ = .ok (decoded h input) := by
  simp [Psbt.decode, h.readGlobal, h.version, h.counts, read, h.readOutputs,
    decoded, bind, Except.bind, pure, Except.pure]

private theorem published_checked (h : Checks s) :
    s.published.checked = .ok s.published := by
  have read : decodeInput 0 [s.prevout,
      ⟨recordKey KeyType.inFinalScriptWitness, serializeWitness s.witness⟩] =
      .ok { witnessUtxo := some h.spent, finalScriptWitness := some s.witness } := by
    simp only [decodeInput, List.foldlM_cons, bind, Except.bind, h.readUtxo,
      inputStep_finalWitness 0 _ s.witness h.fits.1 h.fits.2]
    rfl
  unfold Psbt.checked Spend.published
  rw [decode_one h read]
  rfl

private theorem update (s : Spend) (extra : Bool) :
    (s.pending extra).modifyInput 0 (finalizedInputMap · { witness := s.witness }) =
      .ok s.published := by
  cases extra <;> rfl

private theorem generated (h : Checks s) (extra : Bool)
    (xz : (serializeByteVector s.x).size ≤ (serializeByteVector s.z).size)
    (yz : (serializeByteVector s.y).size ≤ (serializeByteVector s.z).size) :
    (decoded h (s.fields h.spent extra)).finalInput {} 0 s.descriptor =
      .ok { witness := s.witness } := by
  let d := decoded h (s.fields h.spent extra)
  have read : d.input 0 = .ok (s.fields h.spent extra) := rfl
  have tx : d.unsignedTransaction = .ok h.tx := by
    simp [DecodedPsbt.unsignedTransaction, d, decoded, h.unsigned]
  have spent : d.spentOutput 0 = .ok h.spent := by
    simp only [DecodedPsbt.spentOutput, read, tx, liftPsbt, Except.mapError,
      bind, Except.bind, h.hasInput]
    rfl
  have prepared : prepareFinalization d 0 s.descriptor = .ok ⟨h.compiled, h.spent, h.tx⟩ := by
    simp [prepareFinalization, h.compile, spent, tx, liftPsbt, Except.mapError,
      bind, Except.bind, pure, Except.pure]
  have output : checkFinalizerOutput h.compiled h.spent = .ok () := by
    simp [checkFinalizerOutput, h.program, pure, Except.pure]
  have sane : checkSaneSurface .p2wsh (.core (.multi 2 [s.a, s.b, s.c])) = .ok h.sane := h.check
  have gen : finalizeWitnessV0 {} d 0 (s.fields h.spent extra) s.descriptor
      (.core (.multi 2 [s.a, s.b, s.c])) = .ok { witness := s.witness } := by
    simp only [finalizeWitnessV0, prepared, bind, Except.bind, h.script, output,
      sane, Except.mapError, arguments h extra xz yz, h.native]
    change (match verifyWitnessV0Final {} h.tx 0 h.compiled { witness := s.witness }
        h.spent.amount with
      | .ok () => pure _
      | .error _ => throw FinalizeError.unavailable) = _
    rw [h.verified]
    rfl
  apply checkWitness_bind_eq_ok.mpr
  exact ⟨gen, h.fits⟩

private theorem run (h : Checks s) (extra : Bool)
    (xz : (serializeByteVector s.x).size ≤ (serializeByteVector s.z).size)
    (yz : (serializeByteVector s.y).size ≤ (serializeByteVector s.z).size) :
    (s.pending extra).finalizeInput {} 0 s.descriptor = .ok s.published := by
  have read : (s.pending extra).decode = .ok (decoded h (s.fields h.spent extra)) :=
    decode_one h (h.readInput extra)
  simp only [Psbt.finalizeInput, read, liftPsbt, Except.mapError, bind, Except.bind,
    generated h extra xz yz, update, published_checked h]
  rfl

/-- Adding an accepted third signature that is no cheaper than either
existing signature preserves the entire published PSBT, including the
serialized final witness. Both inputs start without either final field. -/
theorem finalizeInput_same_witness (s : Spend) (h : Checks s)
    (xz : (serializeByteVector s.x).size ≤ (serializeByteVector s.z).size)
    (yz : (serializeByteVector s.y).size ≤ (serializeByteVector s.z).size) :
    (s.pending false).finalizeInput {} 0 s.descriptor = .ok s.published ∧
    (s.pending true).finalizeInput {} 0 s.descriptor = .ok s.published :=
  ⟨run h false xz yz, run h true xz yz⟩

end LeanMiniscript.Psbt.WitnessObservation
