import LeanMiniscript.Extraction.LegacyConjunctionProofs
import LeanMiniscript.Extraction.TapscriptWitnessMaterial

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

/-- Under STRICTENC, a transaction-valid signature can occupy none of the
selector or SEC-key slots of a canonical dissatisfaction. -/
theorem checked_signature_roles {t root} {s : Spend t root} (run : Run s)
    (strict : s.flags.script.strictEncoding = true) {item k}
    (encoded : checkSigEncodingFor s.flags.script .base item k = .ok ())
    (valid : EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes item k) :
    item ≠ falseElement ∧ item ≠ trueElement ∧ ∀ j ∈ root.keys, item ≠ j.bytes := by
  have der : DerPolicy.Strict item := by
    by_contra bad
    have nonempty := valid.1
    simp [checkSigEncodingFor, checkECDSAEncoding, DerPolicy.check_eq, strict, nonempty,
      bad, bind, Except.bind] at encoded
  refine ⟨fun eq => valid.1 (eq ▸ rfl), ?_, ?_⟩
  · rintro rfl
    have length : 9 ≤ trueElement.size := der.1
    contradiction
  · rintro j hj rfl
    have empty := run.emptyEncoding j hj
    have sec : isCompressedOrUncompressedPubKey j.bytes = true := by
      cases h : isCompressedOrUncompressedPubKey j.bytes <;>
        simp_all [checkSigEncodingFor, checkPubKeyEncoding, bind, Except.bind]
    have tag := der.2.2.1
    simp [isCompressedOrUncompressedPubKey, tag] at sec

/-- With STRICTENC, a valid BASE signature found in a child's published
material is the selected signature for its key in that child. The witness
material classification applies to both generated projections. -/
theorem checked_source_signature {t root source} {s : Spend t root} (run : Run s) {args other}
    (reuse : Reuse s args other) (strict : s.flags.script.strictEncoding = true)
    {item k} (observed : item ∈ other) (member : k ∈ root.keys)
    (keys : ∀ j ∈ source.keys, j ∈ root.keys) (locks : ∀ l ∈ source.hashLocks, l ∈ root.hashLocks)
    (material : TapscriptWitness.Material source s.env item)
    (encoded : checkSigEncodingFor s.flags.script .base item k.bytes = .ok ())
    (valid : EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes item k.bytes) :
    k ∈ source.keys ∧ s.env.signatureFor k = some item := by
  obtain ⟨empty, one, pubkey⟩ := checked_signature_roles run strict encoded valid
  rcases material with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, hit⟩ | ⟨l, hl, opening⟩
  · exact (empty rfl).elim
  · exact (one rfl).elim
  · exact (pubkey j (keys j hj) rfl).elim
  · obtain rfl := reuse.uniqueKey item observed k member j (keys j hj) valid (run.signature j (keys j hj) item hit).1
    exact ⟨hj, hit⟩
  · exact (reuse.disjoint item (reuse.signature item observed k member valid) l (locks l hl)
      opening k member valid).elim

/-- A competitive CHECKSIG slot that returns normally on the fixed BASE
script supplies either the published lookup or the empty vector. The
policy flags govern encoding, deletion and failed checks individually. -/
theorem competing_pk_check_iff {t root} {s : Spend t root} (run : Run s) {args other}
    (generated : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (fixedCode : s.flags.script.constScriptCode = true)
    (nullFail : s.flags.script.nullFail = true) {item k} (observed : item ∈ other) (member : k ∈ root.keys)
    (value : Bool) :
    pkCheck s.flags.script s.context s.oracles s.compiled.bytes item k.bytes = .ok value ↔
      (if value then s.env.signatureFor k = some item else item = falseElement) := by
  refine ⟨?_, generated_pk_check s run k member value item⟩
  intro checked
  cases value with
  | false => exact pkCheck_false_empty s nullFail checked
  | true =>
    obtain ⟨guard, encoded, valid⟩ := (pk_transaction_iff ..).mp checked
    rw [LegacyDeletion.unchanged_of_zero _ _ (guard fixedCode)] at valid
    have disclosed := reuse.signature item observed k member valid
    have material := TapscriptWitness.satisfy_material (satisfyFinal_some_satisfy generated) item disclosed
    exact (checked_source_signature run reuse strict observed member (fun _ h => h) (fun _ h => h)
      material encoded valid).2

end LeanMiniscript.Miniscript.Legacy
