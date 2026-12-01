import LeanMiniscript.Extraction.VerifyScriptBoundaryProofs

namespace LeanMiniscript.Extraction.VerifyBoundary

open LeanMiniscript.Script

/-- A complete walk through GetOp boundaries, including OP_RESERVED. -/
inductive Pushes (bytes : ByteArray) : Nat → Prop where
  | endOfScript {pos} (atEnd : pos = bytes.size) : Pushes bytes pos
  | next {pos op} (read : readCoreRawInstruction bytes pos = .ok op)
      (allowed : op.opcode.toNat ≤ 0x60) (tail : Pushes bytes op.nextOffset) :
      Pushes bytes pos

private theorem scan_pushes (bytes : ByteArray) (fuel pos : Nat)
    (bounded : pos ≤ bytes.size) (enough : bytes.size - pos < fuel) :
    CorePushOnly.scan bytes fuel pos = true ↔ Pushes bytes pos := by
  induction fuel generalizing pos with
  | zero => omega
  | succ fuel ih =>
    by_cases atEnd : bytes.size ≤ pos
    · simp only [CorePushOnly.scan, if_pos atEnd, true_iff]
      exact .endOfScript (by omega)
    rw [CorePushOnly.scan, if_neg atEnd]
    cases read : readCoreRawInstruction bytes pos with
    | error e =>
      simp only [Bool.false_eq_true, false_iff]
      intro path
      cases path with
      | endOfScript => omega
      | next h => simp [read] at h
    | ok op =>
      obtain ⟨_, advance, stop⟩ := readCoreRawInstruction_bounds read
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih _ stop (by omega)]
      constructor
      · rintro ⟨h, tail⟩
        exact .next read h tail
      · intro path
        cases path with
        | endOfScript => omega
        | next h allowed tail => cases h.symm.trans read; exact ⟨allowed, tail⟩

theorem pushOnly_iff (bytes : ByteArray) : coreScriptIsPushOnly bytes = true ↔ Pushes bytes 0 :=
  scan_pushes _ _ _ (by omega) (by omega)

/-- HASH160, a direct push of 20 bytes, then EQUAL at the final position. -/
def PayToScriptHash (b : ByteArray) : Prop :=
  b.size = 23 ∧ b[0]? = some 0xa9 ∧ b[1]? = some 0x14 ∧ b[22]? = some 0x87

theorem p2sh_iff (b : ByteArray) : coreScriptIsP2SH b = true ↔ PayToScriptHash b := by
  by_cases width : b.size = 23
  · simp [PayToScriptHash, coreScriptIsP2SH, width, getElem?_pos, getElem!_pos, and_assoc]
  · simp [PayToScriptHash, coreScriptIsP2SH, width]

/-- BIP141 version opcode and direct push. The program length must account
for the entire byte string, including its two-byte header. -/
def program? (b : ByteArray) : Option (Nat × ByteArray) :=
  if 4 ≤ b.size ∧ b.size ≤ 42 ∧ b.size = b[1]!.toNat + 2 then
    let op := b[0]!.toNat
    let body := b.extract 2 b.size
    if op = 0 then some (0, body)
    else if 81 ≤ op ∧ op ≤ 96 then some (op - 80, body)
    else none
  else none

theorem program_eq (b : ByteArray) : decodeCoreWitnessProgram? b = program? b := by
  by_cases width : 4 ≤ b.size ∧ b.size ≤ 42
  · have lo : ¬b.size < 4 := by omega
    have hi : ¬42 < b.size := by omega
    by_cases n : b[1]!.toNat + 2 = b.size <;>
      by_cases zero : b[0]!.toNat = 0 <;>
      by_cases ver : 81 ≤ b[0]!.toNat ∧ b[0]!.toNat ≤ 96 <;>
      simp [program?, decodeCoreWitnessProgram?, width.1, width.2, lo, hi, n,
        eq_comm (a := b.size), zero, ver, bind, Option.bind]
  · have h : b.size < 4 ∨ 42 < b.size := by omega
    rcases h with lo | hi
    · simp [program?, decodeCoreWitnessProgram?, lo, show ¬4 ≤ b.size by omega]
    · simp [program?, decodeCoreWitnessProgram?, hi, show ¬b.size ≤ 42 by omega]

theorem program_width {b : ByteArray} {vp} (h : program? b = some vp) :
    4 ≤ b.size ∧ b.size ≤ 42 := by
  unfold program? at h
  split at h
  · exact ⟨‹_ ∧ _ ∧ _›.1, ‹_ ∧ _ ∧ _›.2.1⟩
  · contradiction

/-- BIP141 wrapped witness requires a single direct push of the whole
redeem program, even when an equivalent push would leave the same stack. -/
def directPush (b : ByteArray) : ByteArray :=
  ⟨(UInt8.ofNat b.size :: b.data.toList).toArray⟩

theorem wrapped_push_eq {b : ByteArray} {vp} (h : program? b = some vp) :
    coreSignaturePush b = directPush b := by
  have width := (program_width h).2
  simp [coreSignaturePush, serializeLengthPrefixedPush, pushDataPrefix,
    show b.size < 76 by omega, directPush, bind, Except.bind, pure, Except.pure]
  rfl

end LeanMiniscript.Extraction.VerifyBoundary
