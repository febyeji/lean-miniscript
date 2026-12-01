import LeanMiniscript.Extraction.LegacyGeneratedThresholdProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

variable {t : Target} {root : CoreFragment} (s : Spend t root)

-- Reduce active BASE instructions with the enclosing state's resource bounds.
local macro "base_atom" spend:ident st:ident : tactic => `(tactic| (
  try have := (show ¬201 < ($st).operationCount + 1 by omega)
  try have := (show ¬201 < ($st).operationCount + 1 + 1 by omega)
  try have := (show ¬1000 < ($st).stack.length + ($st).altStack.length by omega)
  try have := (show ¬1000 < ($st).stack.length + 1 + ($st).altStack.length by omega)
  try have := (show ¬1000 < ($st).stack.length + 1 + 1 + ($st).altStack.length by omega)
  try have := (show ¬1000 < ($st).stack.length + 1 + 1 + 1 + ($st).altStack.length by omega)
  simp +decide [runSegment, runtimeStep, chargeOperations, chargedOperationCount,
    opcodeKeyCount, ScriptCodeOracles.forStep, instructionSignatures, removeSignatures,
    runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags,
    prepareValidationWeight, checkRuntimeStack, evaluate, show ($spend).context.sigVersion = .base from rfl,
    maxOpsPerScript, maxStackSize, maxScriptElementSize, bind, Except.bind, Except.map, pure, Except.pure, *]))

private theorem sizeCheck (b : ByteArray) (width : b.size = 32) :
    BaseFrame s [.op .OP_SIZE, .pushNum 32, .op .OP_EQUALVERIFY] [b] [b] 2 3 := by
  intro st active room fits
  base_atom s st

private def hashOpcode : HashLock → Opcode
  | .sha256 _ => .OP_SHA256
  | .hash256 _ => .OP_HASH256
  | .ripemd160 _ => .OP_RIPEMD160
  | .hash160 _ => .OP_HASH160

private theorem digestFrame (l : HashLock) (b : ByteArray) :
    BaseFrame s [.op (hashOpcode l)] [b]
      [WitnessMaterial.digest (s.oracles .base s.compiled.bytes) l b] 1 1 := by
  intro st active room fits
  cases l <;> simp only [hashOpcode, WitnessMaterial.digest] <;> base_atom s st

private theorem compareDigest (b : ByteArray) (small : b.size ≤ 520) (verify : Bool) :
    BaseFrame s [.pushData b, .op (if verify then .OP_EQUALVERIFY else .OP_EQUAL)] [b]
      (if verify then [] else [trueElement]) 1 2 := by
  intro st active room fits
  have bound := Nat.not_lt.mpr small
  cases verify <;> base_atom s st

/-- A selected 32-byte opening passes the size guard and the committed digest
comparison, including the EQUALVERIFY emitted by v:. -/
theorem BaseFrame.hashLock (l : HashLock) (allowed : fragmentAllowed l.fragment = true)
    (b : ByteArray) (opening : WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b = true)
    (verify : Bool) :
    BaseFrame s (compileConcrete (if verify then .v l.fragment else l.fragment)) [b]
      (if verify then [] else [trueElement]) 4 3 := by
  obtain ⟨width, digest⟩ := of_decide_eq_true opening
  have small : l.expected.size ≤ 520 := by
    cases l <;> simp_all [HashLock.fragment, fragmentAllowed, HashLock.expected, Hash160.size, Hash256.size]
  have hash := digestFrame s l b
  rw [digest] at hash
  have frame := ((sizeCheck s b width).append hash).append (compareDigest s _ small verify)
  cases l <;> cases verify <;> exact frame

theorem DynamicRows.hashLock (run : Run s) (l : HashLock) (allowed : fragmentAllowed l.fragment = true)
    (mem : l ∈ root.hashLocks) (verify : Bool) :
    DynamicRows s (if verify then .v l.fragment else l.fragment) (!verify) := by
  intro sat w gen
  have selected : sat = true ∧ some w = List.singleton <$> s.env.preimageFor l := by
    cases verify <;> cases sat <;> cases l <;> simp_all [generatedRow, HashLock.fragment]
  obtain ⟨rfl, chosen⟩ := selected
  cases opening : s.env.preimageFor l with
  | none => simp [opening] at chosen
  | some b =>
    simp [opening, List.singleton] at chosen
    subst w
    have frame := BaseFrame.hashLock s l allowed b (run.preimages l mem b opening) verify
    refine ⟨0, ⟨0, ?_, Nat.le_refl _⟩, ?_⟩
    · cases verify <;> cases l <;> rfl
    · have cost : staticOpCount (if verify then .v l.fragment else l.fragment) = 4 := by
        cases verify <;> cases l <;> rfl
      dsimp only
      rw [cost]
      cases verify <;> exact ⟨by change 1 ≤ 4; decide, frame.weakenPeak (by decide)⟩

theorem BaseFrame.keyHash (k : PubKey) :
    BaseFrame s (compileConcrete (.pk_h k)) [k.bytes] [k.bytes] 3 3 := by
  have dup : BaseFrame s [.op .OP_DUP] [k.bytes] [k.bytes, k.bytes] 1 2 := by
    intro st active room fits
    base_atom s st
  let h := concreteKeyHash k
  have hashed : BaseFrame s [.op .OP_HASH160] [k.bytes] [h.bytes] 1 1 := digestFrame s (.hash160 h) _
  have width : h.bytes.size ≤ 520 := Nat.le_trans (Nat.le_of_eq (concreteKeyHash_size k)) (by decide)
  exact (dup.append (hashed.suffix [k.bytes])).append ((compareDigest s h.bytes width true).suffix [k.bytes])

/-- PKH reveals the selected key above the signature. Its HASH160 comparison
preserves that key for the parent's CHECKSIG or CHECKSIGVERIFY. -/
theorem DynamicRows.pkh (run : Run s) (k : PubKey) (mem : k ∈ root.keys) (verify : Bool) :
    DynamicRows s (if verify then .v (.c (.pk_h k)) else .c (.pk_h k)) (!verify) := by
  intro sat w gen
  have verified : verify = true → sat = true := by
    cases verify <;> cases sat <;> simp_all [generatedRow, dissatisfy, satisfactionCandidates, CandidateResult.usableWitness?]
  obtain ⟨sig, rfl, sel⟩ : ∃ sig, w = [sig, k.bytes] ∧
      (if sat then s.env.signatureFor k = some sig else sig = falseElement) := by
    cases verify <;> cases sat <;> cases h : s.env.signatureFor k <;> simp_all [generatedRow]
  have checkKey := (BaseFrame.keyHash s k).suffix [sig]
  have result := checkKey.append (BaseFrame.checkSig s run k mem sig sat sel verify verified)
  refine ⟨0, ⟨0, ?_, Nat.le_refl _⟩, ?_⟩
  · cases verify <;> cases sat <;> first | rfl | contradiction
  · cases verify <;> exact ⟨by change 2 ≤ 4; decide, result.weakenPeak (by change 4 ≤ 13; decide)⟩

/-- A constant has one usable projection and needs one free stack slot. -/
theorem DynamicRows.constant (b : Bool) : DynamicRows s (if b then .one else .zero) true := by
  intro sat w gen
  have eq : w = [] ∧ sat = b := by cases b <;> cases sat <;> simp_all [generatedRow] <;> contradiction
  obtain ⟨rfl, rfl⟩ := eq
  refine ⟨0, ⟨0, ?_, Nat.le_refl _⟩, ?_⟩
  · cases sat <;> rfl
  · refine ⟨Nat.zero_le _, ?_⟩
    intro st active room fits
    cases sat <;>
      change runSegment _ _ _ [.pushNum _] st = _ <;>
      change st.stack.length + st.altStack.length + 1 ≤ 1000 at room <;>
      base_atom s st <;> rfl

end LeanMiniscript.Miniscript.Legacy
