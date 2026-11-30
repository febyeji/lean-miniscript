import LeanMiniscript.Bitcoin.EcdsaProofs
import LeanMiniscript.Script.DerPolicyProofs

namespace LeanMiniscript.Bitcoin.StrictDer
open Secp256k1 LeanMiniscript.Script

/-- Scalar values of the two BIP66 INTEGER payloads, including any
sign-protecting zero. The final hash-type byte belongs to neither integer. -/
def scalars (sig : ByteArray) : Nat × Nat :=
  let r := sig[3]!.toNat
  let s := sig[r+5]!.toNat
  (Bip340.integer (sig.extract 4 (4+r)), Bip340.integer (sig.extract (r+6) (r+6+s)))

private def value (bs : List UInt8) := Bip340.integer ⟨bs.toArray⟩

private theorem value_cons (b : UInt8) (bs : List UInt8) :
    value (b::bs) = b.toNat * 256^bs.length + value bs := by
  simp only [value, Bip340.integer]
  rfl

private theorem trimmed_value (bs : List UInt8) :
    value (bs.dropWhile (· == 0)) = value bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases z : b = 0
    · simp [List.dropWhile, z, ih, value_cons]
    · have nz : (b == 0) = false := Bool.eq_false_iff.mpr fun h => z (beq_iff_eq.mp h)
      simp only [List.dropWhile, nz]

private theorem wide_overflows (bs : List UInt8) (wide : 32 < (bs.dropWhile (· == 0)).length) :
    order ≤ value bs := by
  induction bs with
  | nil => simp at wide
  | cons b bs ih =>
    by_cases z : b = 0
    · simp [List.dropWhile, z] at wide
      simpa [z, value_cons] using ih wide
    · have nz : (b == 0) = false := Bool.eq_false_iff.mpr fun h => z (beq_iff_eq.mp h)
      simp only [List.dropWhile, nz, List.length_cons] at wide
      have positive : 1 ≤ b.toNat := by
        have h : b.toNat ≠ 0 := fun zero => z (UInt8.toNat_inj.mp zero)
        omega
      have power := Nat.pow_le_pow_right (by decide : 0 < 256) (by omega : 32 ≤ bs.length)
      have scale := Nat.mul_le_mul_right (256^bs.length) positive
      rw [value_cons]
      have : order ≤ 256^32 := by decide
      omega

-- Only the short length case is reachable once the 73-byte BIP66 bound holds.
open Lean in
local macro "lengthReader" : term =>
  pure (mkIdent (mkPrivateNameCore `LeanMiniscript.Bitcoin.ECDSA `LeanMiniscript.Bitcoin.ECDSA.readLength))

open Lean in
local macro "unfoldLengthReader" : tactic => do
  let id := mkIdent (mkPrivateNameCore `LeanMiniscript.Bitcoin.ECDSA `LeanMiniscript.Bitcoin.ECDSA.readLength)
  `(tactic| unfold $id:ident)

private theorem shortLength (b : ByteArray) (i : Nat) (hi : i < b.size) (small : b[i]!.toNat < 128) :
    lengthReader b i = some (b[i]!.toNat, i+1) := by
  unfoldLengthReader
  simp only [Nat.not_le.mpr hi, if_false, small, if_true, Id.run, pure, Pure.pure]

/-- Core returns the invalid pair when either scalar is out of range. -/
def checked (r s : Nat) : Nat × Nat :=
  if order ≤ r ∨ order ≤ s then (0,0) else (r,s)

private theorem converted (a b : ByteArray) :
    (let xs := a.data.toList.dropWhile (· == 0)
     let ys := b.data.toList.dropWhile (· == 0)
     if xs.length > 32 || ys.length > 32 then some (0,0)
     else
       let r := decodeBE ⟨xs.toArray⟩
       let s := decodeBE ⟨ys.toArray⟩
       if r ≥ order || s ≥ order then some (0,0) else some (r,s)) =
      some (checked (Bip340.integer a) (Bip340.integer b)) := by
  have eq (t : ByteArray) : value t.data.toList = Bip340.integer t := by simp [value]
  have read (t : ByteArray) : decodeBE ⟨(t.data.toList.dropWhile (· == 0)).toArray⟩ = Bip340.integer t :=
    (Bip340.decodeBE_eq _).trans ((trimmed_value _).trans (eq t))
  simp only [read, Bool.or_eq_true, decide_eq_true_eq, checked]
  split
  · rename_i overflow
    rcases overflow with h | h
    · rw [if_pos (Or.inl ((eq a) ▸ wide_overflows _ h))]
    · rw [if_pos (Or.inr ((eq b) ▸ wide_overflows _ h))]
  · split <;> rfl

private theorem parseShort (b : ByteArray) (r s : Nat) (n : b.size = 6+r+s)
    (seq : b[0]! = 0x30) (short : b[1]!.toNat < 128)
    (rt : b[2]! = 2) (rl : b[3]!.toNat = r) (rs : r < 128)
    (st : b[4+r]! = 2) (sl : b[5+r]!.toNat = s) (ss : s < 128) :
    ECDSA.parseLaxDER b = some
      (checked (Bip340.integer (b.extract 4 (4+r))) (Bip340.integer (b.extract (6+r) (6+r+s)))) := by
  have hr := shortLength b 3 (by omega) (by omega)
  have hs := shortLength b (5+r) (by omega) (by omega)
  simp only [rl] at hr
  simp only [sl] at hs
  simp only [ECDSA.parseLaxDER, show ¬ b.size < 2 by omega, decide_false, seq, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, if_false, Nat.not_le.mpr short, Nat.add_zero,
    show ¬ 2 ≥ b.size by omega, rt, hr, bind, Option.bind, pure, Pure.pure,
    show ¬ r > b.size - 4 by omega, show ¬ 4+r ≥ b.size by omega, st,
    show 4+r+1 = 5+r by omega, hs, show 5+r+1 = 6+r by omega,
    show ¬ s > b.size - (6+r) by omega]
  exact converted (b.extract 4 (4+r)) (b.extract (6+r) (6+r+s))

theorem parseLaxDER_eq {sig : ByteArray} (strict : DerPolicy.Strict sig) :
    ECDSA.parseLaxDER (sig.extract 0 (sig.size-1)) = some (checked (scalars sig).1 (scalars sig).2) := by
  let r := sig[3]!.toNat
  let s := sig[5+r]!.toNat
  obtain ⟨minSize,maxSize,seq,seqLen,size,rInt,sInt⟩ := strict
  obtain ⟨rt,_,_,_⟩ := rInt
  obtain ⟨st,_,_,_⟩ := sInt
  let b := sig.extract 0 (sig.size-1)
  have sz : sig.size = 7+r+s := size
  have bn : b.size = 6+r+s := by simp [b, ByteArray.size_extract]; omega
  have atByte (i : Nat) (h : i < b.size) : b[i]! = sig[i]! := by
    have orig : i < sig.size := by omega
    rw [getElem!_pos _ i h, getElem!_pos _ i orig]
    simp [b, ByteArray.getElem_extract]
  have h := parseShort b r s bn ((atByte 0 (by omega)).trans seq)
    (by rw [atByte 1 (by omega),seqLen]; omega) ((atByte 2 (by omega)).trans rt)
    (by rw [atByte 3 (by omega)]) (by omega)
    (by rw [atByte _ (by omega), Nat.add_comm 4 r]; exact st)
    (by rw [atByte _ (by omega)]) (by omega)
  have sub (i j : Nat) (hj : j ≤ sig.size-1) : b.extract i j = sig.extract i j := by
    simp [b, ByteArray.extract_extract, Nat.min_eq_left hj]
  have scal : scalars sig = (Bip340.integer (sig.extract 4 (4+r)),
      Bip340.integer (sig.extract (6+r) (6+r+s))) := by
    change (_, Bip340.integer (sig.extract (r+6) (r+6+sig[r+5]!.toNat))) = _
    rw [Nat.add_comm r 5, Nat.add_comm r 6]
  rw [scal]
  refine h.trans (congrArg some ?_)
  rw [sub 4 (4+r) (by omega), sub (6+r) (6+r+s) (by omega)]

/-- Once BIP66 holds, the entire ECDSA equation uses the two positional
integers in the signature. A zero or out-of-range scalar causes rejection. -/
theorem verify_iff {sig : ByteArray} (strict : DerPolicy.Strict sig) (key digest : ByteArray) :
    ECDSA.verify (sig.extract 0 (sig.size-1)) key digest = true ↔
    let rs := scalars sig
    digest.size = 32 ∧ 0 < rs.1 ∧ rs.1 < order ∧ 0 < rs.2 ∧ rs.2 < order ∧
      ∃ p, EcdsaSpec.ParsesKey key p ∧ EcdsaSpec.Equation p rs.1 rs.2 (Bip340.integer digest) := by
  simp only [EcdsaSpec.verify_iff, EcdsaSpec.Accepts, parseLaxDER_eq strict, Option.some.injEq, exists_eq_left']
  generalize scalars sig = rs
  rcases rs with ⟨r,s⟩
  by_cases overflow : order ≤ r ∨ order ≤ s
  · simp [checked, overflow]
    omega
  · have rb : r < order := by omega
    have sb : s < order := by omega
    simp only [checked, if_neg overflow, rb, sb, true_and]
    constructor
    · rintro ⟨d,p,k,hr,hs,h⟩; exact ⟨d,by omega,by omega,p,k,h⟩
    · rintro ⟨d,hr,hs,p,k,h⟩; exact ⟨d,p,k,by omega,by omega,h⟩

theorem low_iff_parsed {sig : ByteArray} (strict : DerPolicy.Strict sig) {rs : Nat × Nat}
    (parsed : ECDSA.parseLaxDER (sig.extract 0 (sig.size-1)) = some rs) :
    isLowDERSignature sig = true ↔ rs.2 ≤ order/2 := by
  rw [parseLaxDER_eq strict] at parsed
  cases Option.some.inj parsed
  rw [DerPolicy.low_iff]
  unfold DerPolicy.Low
  simp only [strict, true_and]
  unfold scalars checked
  simp only [Nat.add_comm 5 sig[3]!.toNat]
  split <;> simp_all <;> omega

end LeanMiniscript.Bitcoin.StrictDer
