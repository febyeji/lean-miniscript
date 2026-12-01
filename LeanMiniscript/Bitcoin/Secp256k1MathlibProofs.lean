import LeanMiniscript.Bitcoin.Secp256k1PrimeProofs
import Mathlib.Data.Nat.Prime.Defs

namespace LeanMiniscript.Bitcoin.Secp256k1

/-- The kernel-checked Lucas certificates provide the primality facts used
by Mathlib's coordinate field and additive-order lemmas. -/
theorem field_natPrime : Nat.Prime field := Nat.prime_def.mpr field_prime

theorem order_natPrime : Nat.Prime order := Nat.prime_def.mpr order_prime

end LeanMiniscript.Bitcoin.Secp256k1
