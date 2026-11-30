import LeanMiniscript.Script.SignatureEncoding
import LeanMiniscript.Bitcoin.Bip340Proofs

namespace LeanMiniscript.Script.DerPolicy

open Bitcoin Bitcoin.Secp256k1

/-- The tag, sign and minimality rules for a nonnegative DER INTEGER.
The sign-protecting zero is permitted exactly when the next byte needs it. -/
def IntegerAt (sig : ByteArray) (tag len : Nat) : Prop :=
  sig[tag]! = 2 ∧ len ≠ 0 ∧ sig[tag+2]! &&& 0x80 = 0 ∧
    ¬ (1 < len ∧ sig[tag+2]! = 0 ∧ sig[tag+3]! &&& 0x80 = 0)

/-- A SEQUENCE of two minimally encoded integers and one Script hash-type byte. -/
def Strict (sig : ByteArray) : Prop :=
  let r := sig[3]!.toNat
  let s := sig[5+r]!.toNat
  9 ≤ sig.size ∧ sig.size ≤ 73 ∧ sig[0]! = 0x30 ∧ sig[1]!.toNat = sig.size - 3 ∧
    sig.size = 7+r+s ∧ IntegerAt sig 2 r ∧ IntegerAt sig (r+4) s

theorem strict_iff (sig : ByteArray) : isValidSignatureEncoding sig = true ↔ Strict sig := by
  unfold isValidSignatureEncoding Strict IntegerAt
  dsimp only [Id.run, pure, Pure.pure]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, beq_iff_eq]
  grind (splits := 50)

def Low (sig : ByteArray) : Prop :=
  let rLen := sig[3]!.toNat
  let sLen := sig[5+rLen]!.toNat
  let r := Bip340.integer (sig.extract 4 (4+rLen))
  let s := Bip340.integer (sig.extract (rLen+6) (rLen+6+sLen))
  Strict sig ∧ (order ≤ r ∨ order ≤ s ∨ s ≤ order / 2)

theorem low_iff (sig : ByteArray) : isLowDERSignature sig = true ↔ Low sig := by
  have read (b : ByteArray) :
      b.data.foldl (fun n d => n * 256 + d.toNat) 0 = Bip340.integer b := by
    simpa [decodeBE, Nat.mul_comm] using Bip340.decodeBE_eq b
  unfold isLowDERSignature Low
  simp only [read, ← strict_iff, secp256k1HalfOrder, secp256k1Order]
  cases isValidSignatureEncoding sig <;> simp [or_assoc]

open Classical in
/-- The first encoding error selected by the three flags on a Script signature. -/
theorem check_eq (flags : ScriptFlags) (sig : ByteArray) :
    checkSignatureEncoding flags sig =
      (if sig.size = 0 then .ok ()
       else if (flags.derSig || flags.lowS || flags.strictEncoding) ∧ ¬ Strict sig then .error .sigDer
       else if flags.lowS ∧ ¬ Low sig then .error .sigHighS
       else if flags.strictEncoding ∧ isDefinedHashtypeSignature sig = false then .error .sigHashType
       else .ok ()) := by
  classical
  simp [checkSignatureEncoding, ← strict_iff, ← low_iff]

end LeanMiniscript.Script.DerPolicy
