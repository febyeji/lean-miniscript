import LeanMiniscript.Bitcoin.Schnorr

namespace LeanMiniscript.Bitcoin.Bip340

open Secp256k1

private def digits : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat * 256 ^ bs.length + digits bs

/-- Unsigned base-256 positional value, most significant byte first. -/
def integer (bytes : ByteArray) : Nat := digits bytes.data.toList

theorem decodeBE_eq (bytes : ByteArray) : decodeBE bytes = integer bytes := by
  have fold (xs : List UInt8) (acc : Nat) : xs.foldl (fun n b => 256 * n + b.toNat) acc =
      acc * 256 ^ xs.length + digits xs := by
    induction xs generalizing acc with
    | nil => simp [digits]
    | cons b bs ih =>
      simp only [List.foldl_cons, ih, List.length_cons, Nat.pow_succ, digits, Nat.add_mul, Nat.add_assoc]
      ac_rfl
  simpa [decodeBE, integer, Array.foldl_toList] using fold bytes.data.toList 0

/-- BIP340 lift_x as a parsing relation. The square candidate must solve
y² = x³ + 7 modulo p; its parity selects the returned representative. -/
def ParsesKey (key : ByteArray) (point : Nat × Nat) : Prop :=
  let x := integer key
  let c := (x ^ 3 + 7) % field
  let y := powMod c ((field + 1) / 4) field
  key.size = 32 ∧ x < field ∧ y ^ 2 % field = c ∧
    point = (x, if y % 2 = 0 then y else field - y)

/-- The signature consists of a field coordinate and an order-bounded scalar. -/
def ParsesSignature (sig : ByteArray) (r s : Nat) : Prop :=
  sig.size = 64 ∧ r = integer (sig.extract 0 32) ∧ s = integer (sig.extract 32 64) ∧
    r < field ∧ s < order

private theorem curveRhs (x : Nat) : ((x * x % field) * x + 7) % field = (x ^ 3 + 7) % field := by
  rw [← Nat.mod_add_mod ((x * x % field) * x) field 7, Nat.mod_mul_mod, Nat.mod_add_mod]
  simp [Nat.pow_succ]

theorem parsesKey_iff (key : ByteArray) (p : Nat × Nat) :
    ParsesKey key p ↔ key.size = 32 ∧ liftX (decodeBE key) = some p := by
  unfold ParsesKey liftX
  rw [decodeBE_eq, curveRhs]
  by_cases fieldBound : integer key < field
  · simp only [Nat.not_le.mpr fieldBound, ↓reduceIte, fieldBound, true_and, Nat.pow_two]
    generalize (integer key ^ 3 + 7) % field = c
    generalize powMod c ((field + 1) / 4) field = y
    by_cases square : y * y % field = c
    · simp only [square, ne_self_iff_false, ↓reduceIte, true_and, Option.some.injEq]
      exact and_congr_right fun _ => eq_comm
    · simp [square]
  · simp [fieldBound, Nat.le_of_not_gt fieldBound]

private theorem powMod_lt (a exp m : Nat) (pos : 0 < m) : powMod a exp m < m := by
  rw [powMod]
  split
  · exact Nat.mod_lt _ pos
  · dsimp only
    split <;> exact Nat.mod_lt _ pos

/-- The parsed x-only public key has canonical coordinates and even Y. -/
theorem parsedKey_coordinates {key : ByteArray} {p : Nat × Nat} (parsed : ParsesKey key p) :
    p.1 = integer key ∧ p.1 < field ∧ p.2 < field ∧ p.2 % 2 = 0 := by
  obtain ⟨_, bound, _, point⟩ := parsed
  rw [point]
  generalize (integer key ^ 3 + 7) % field = c
  have yBound := powMod_lt c ((field + 1) / 4) field (by decide)
  have odd : field % 2 = 1 := by decide
  generalize powMod c ((field + 1) / 4) field = y at *
  split <;> simp only [true_and, bound] <;> omega

def challenge (sig key msg : ByteArray) : Nat :=
  integer (taggedHash "BIP0340/challenge" (sig.extract 0 32 ++ key ++ msg)) % order

/-- A finite even-Y R with the signed x-coordinate, for R = sG + (n-e)P.
Point addition, scalar multiplication and tagged SHA256 are primitives. -/
def Accepts (sig key msg : ByteArray) : Prop :=
  let r := integer (sig.extract 0 32)
  let s := integer (sig.extract 32 64)
  ParsesSignature sig r s ∧ ∃ p, ParsesKey key p ∧ ∃ y,
    pointAdd (pointMul generator s) (pointMul (some p) (order - challenge sig key msg)) = some (r, y) ∧
    y % 2 = 0

theorem verify_iff (sig key msg : ByteArray) : Schnorr.verify sig key msg = true ↔ Accepts sig key msg := by
  simp only [Schnorr.verify, Accepts, parsesKey_iff, ParsesSignature, challenge, decodeBE_eq]
  by_cases sigSize : sig.size = 64
  · by_cases keySize : key.size = 32
    · by_cases rBound : integer (sig.extract 0 32) < field
      · by_cases sBound : integer (sig.extract 32 64) < order
        · cases lift : liftX (integer key) with
          | none => simp [sigSize, keySize, Nat.not_le.mpr rBound, Nat.not_le.mpr sBound]
          | some p =>
            cases sum : pointAdd (pointMul generator (integer (sig.extract 32 64)))
                (pointMul (some p) (order - integer (taggedHash "BIP0340/challenge"
                  (sig.extract 0 32 ++ key ++ msg)) % order)) with
            | none => simp [sigSize, keySize, Nat.not_le.mpr rBound, Nat.not_le.mpr sBound, sum]
            | some xy =>
              rcases xy with ⟨x, y⟩
              simp [sigSize, keySize, Nat.not_le.mpr rBound, Nat.not_le.mpr sBound, rBound, sBound, sum, and_comm]
              constructor
              · rintro ⟨even, xEq⟩; exact ⟨y, even, rfl, xEq⟩
              · rintro ⟨_, even, rfl, xEq⟩; exact ⟨even, xEq⟩
        · simp [sigSize, keySize, Nat.le_of_not_gt sBound, sBound]
      · simp [sigSize, keySize, Nat.le_of_not_gt rBound, rBound]
    · simp [keySize]
  · simp [sigSize]

end LeanMiniscript.Bitcoin.Bip340
