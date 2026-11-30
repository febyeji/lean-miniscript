import LeanMiniscript.Extraction.BitcoinCoreWitness
import LeanMiniscript.Extraction.BitcoinCoreExecutionProofs
import LeanMiniscript.Extraction.TypedScriptReader

namespace LeanMiniscript.Extraction

open LeanMiniscript.Script CoreWitnessScan

/-- BIP342's byte values reserved for immediate success. -/
def Bip342OpSuccess (n : Nat) : Prop :=
  n = 80 ∨ n = 98 ∨ (126 ≤ n ∧ n ≤ 129) ∨ (131 ≤ n ∧ n ≤ 134) ∨
  (137 ≤ n ∧ n ≤ 138) ∨ (141 ≤ n ∧ n ≤ 142) ∨ (149 ≤ n ∧ n ≤ 153) ∨
  (187 ≤ n ∧ n ≤ 254)

private theorem opcode_iff (n : Nat) : isCoreOpSuccess n = true ↔ Bip342OpSuccess n := by
  simp [isCoreOpSuccess, Bip342OpSuccess, or_assoc]

/-- Source-order BIP342 scan from a byte offset. A success opcode ends
the derivation at its own instruction boundary. A push advances past its
payload, and a failed GetOp before success ends the scan with that error. -/
inductive TapscriptScan (bytes : ByteArray) : Nat → Except CoreVerificationError Bool → Prop where
  | endOfScript {pos} (atEnd : bytes.size ≤ pos) : TapscriptScan bytes pos (.ok false)
  | malformed {pos} (inside : pos < bytes.size) (read : readCoreRawInstruction bytes pos = .error .badOpcode) :
      TapscriptScan bytes pos (.error (.script .badOpcode))
  | success {pos op} (read : readCoreRawInstruction bytes pos = .ok op)
      (found : Bip342OpSuccess op.opcode.toNat) : TapscriptScan bytes pos (.ok true)
  | next {pos op verdict} (read : readCoreRawInstruction bytes pos = .ok op)
      (ordinary : ¬ Bip342OpSuccess op.opcode.toNat)
      (rest : TapscriptScan bytes op.nextOffset verdict) : TapscriptScan bytes pos verdict

private theorem scan_sound {bytes pos verdict} (path : TapscriptScan bytes pos verdict)
    (fuel : Nat) (enough : bytes.size - pos < fuel) : scanCoreOpSuccess bytes fuel pos = verdict := by
  induction path generalizing fuel with
  | endOfScript atEnd =>
    cases fuel with
    | zero => omega
    | succ => simp [scanCoreOpSuccess, atEnd, pure, Except.pure]
  | malformed inside read =>
    cases fuel with
    | zero => omega
    | succ => simp [scanCoreOpSuccess, Nat.not_le.mpr inside, read, Except.mapError, bind, Except.bind]
  | success read found =>
    obtain ⟨inside, _, _⟩ := readCoreRawInstruction_bounds read
    have success := (opcode_iff _).mpr found
    cases fuel with
    | zero => omega
    | succ => simp [scanCoreOpSuccess, Nat.not_le.mpr inside, read, success, Except.mapError, bind,
        Except.bind, pure, Except.pure]
  | next read ordinary _ ih =>
    obtain ⟨inside, advance, _⟩ := readCoreRawInstruction_bounds read
    have absent := mt (opcode_iff _).mp ordinary
    cases fuel with
    | zero => omega
    | succ fuel => simp [scanCoreOpSuccess, Nat.not_le.mpr inside, read, absent, Except.mapError,
        bind, Except.bind, ih fuel (by omega)]

private theorem scan_complete (bytes : ByteArray) (fuel pos : Nat) (enough : bytes.size - pos < fuel) :
    TapscriptScan bytes pos (scanCoreOpSuccess bytes fuel pos) := by
  induction fuel generalizing pos with
  | zero => omega
  | succ fuel ih =>
    by_cases atEnd : bytes.size ≤ pos
    · simpa [scanCoreOpSuccess, atEnd, pure, Except.pure] using TapscriptScan.endOfScript atEnd
    cases read : readCoreRawInstruction bytes pos with
    | error err =>
      obtain rfl := readCoreRawInstruction_error read
      simpa [scanCoreOpSuccess, atEnd, read, Except.mapError, bind, Except.bind] using
        TapscriptScan.malformed (Nat.lt_of_not_ge atEnd) read
    | ok op =>
      have advance := (readCoreRawInstruction_bounds read).2.1
      cases found : isCoreOpSuccess op.opcode.toNat with
      | true =>
        simpa [scanCoreOpSuccess, atEnd, read, found, Except.mapError, bind, Except.bind, pure, Except.pure]
          using TapscriptScan.success read ((opcode_iff _).mp found)
      | false =>
        simpa [scanCoreOpSuccess, atEnd, read, found, Except.mapError, bind, Except.bind] using
          TapscriptScan.next read (by simp [← opcode_iff, found])
            (ih op.nextOffset (by omega))

theorem coreTapscriptHasOpSuccess_iff (bytes : ByteArray) (verdict : Except CoreVerificationError Bool) :
    coreTapscriptHasOpSuccess bytes = verdict ↔ TapscriptScan bytes 0 verdict := by
  constructor
  · rintro rfl
    exact scan_complete bytes (bytes.size + 1) 0 (by omega)
  · intro path
    exact scan_sound path (bytes.size + 1) (by omega)

end LeanMiniscript.Extraction
