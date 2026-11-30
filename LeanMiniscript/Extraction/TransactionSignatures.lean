import LeanMiniscript.Bitcoin.ECDSA
import LeanMiniscript.Bitcoin.LegacySighash
import LeanMiniscript.Script.CryptoOracle

namespace LeanMiniscript.Extraction

open LeanMiniscript.Bitcoin LeanMiniscript.Script

/-- BASE and witness-v0 signatures carry their hash type in the last byte.
The executor supplies the scriptCode at the reached signature opcode.
Tapscript supplies its BIP341/342 digest directly to the Schnorr checker. -/
def transactionSignatureOracle (tx : Transaction) (index : Nat) (amount : UInt64)
    (version : SignatureVersion) (scriptCode : ByteArray) : CryptoOracle :=
  CryptoOracle.pureLeanHashes (fun signature key _ =>
    if signature.size == 0 then false
    else
      let hashType := UInt32.ofNat signature[signature.size - 1]!.toNat
      let hash := if version == .witnessV0 then
        witnessV0SignatureHash tx index scriptCode amount hashType
        else legacySignatureHash tx index scriptCode hashType
      match hash with
      | .error _ => false
      | .ok digest => ECDSA.verify (signature.extract 0 (signature.size - 1)) key digest)
    Schnorr.verify

end LeanMiniscript.Extraction
