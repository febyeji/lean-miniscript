import LeanMiniscript.Miniscript.LegacyContextProofs
import LeanMiniscript.Psbt.LegacyScriptSigProofs

namespace LeanMiniscript.Miniscript.Legacy
open LeanMiniscript.Bitcoin LeanMiniscript.Psbt

/-- A 72-byte signature uses the pinned upstream estimator's 73-byte
allowance including its push. The explicit public key has its own push. -/
theorem pkh_argument_size (sig key : ByteArray) (sigSize : sig.size = 72) (keyBound : key.size < 76) :
    (serializeArguments [sig, key]).size = 74 + key.size := by
  simp [serializeArguments, pushData, ScriptBytes.pushData, sigSize, keyBound, ByteArray.size_append]
  omega

theorem pkh_compressed_argument_size {sig key : ByteArray} (hs : sig.size = 72) (hk : key.size = 33) :
    (serializeArguments [sig, key]).size = 107 := by rw [pkh_argument_size sig key hs (by omega), hk]

theorem pkh_uncompressed_argument_size {sig key : ByteArray} (hs : sig.size = 72) (hk : key.size = 65) :
    (serializeArguments [sig, key]).size = 139 := by rw [pkh_argument_size sig key hs (by omega), hk]

/-- Legacy consensus compilation accepts a sigless constant. Strict
sanity and the bare relay template are separate predicates. -/
theorem one_compiles : (compile? .p2sh .one).isSome = true ∧ (compile? .bare .one).isSome = true := by decide

end LeanMiniscript.Miniscript.Legacy
