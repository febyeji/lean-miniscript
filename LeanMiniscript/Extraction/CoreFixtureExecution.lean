import LeanMiniscript.Extraction.CoreFixtureTransaction
import LeanMiniscript.Extraction.TaprootTransaction
import LeanMiniscript.Extraction.TransactionSignatures

/-!
Transaction-backed signature callbacks for Bitcoin Core fixtures.
-/

namespace LeanMiniscript.Extraction

open LeanMiniscript.Script

/-- Concrete fixture execution computes each reached signature's transaction
hash from its own hash-type byte and the retained original scriptCode. -/
def executeCoreFixtureScript (fixture : CoreFixtureTransaction)
    (flags : CoreVerificationFlags) : CoreScriptExecutor :=
  let ctx : TxContext := {
    version := fixture.spend.signedVersion
    locktime := fixture.spend.locktime.toNat
    sequence := (fixture.spend.inputs[fixture.inputIndex]!).sequence.toNat
    sigHash := ByteArray.empty
    taproot := some {
      transaction := fixture.spend
      spentOutputs := fixture.spentOutputs
      inputIndex := fixture.inputIndex } }
  executeCoreScript flags ctx (transactionSignatureOracle fixture.spend fixture.inputIndex fixture.amount)

/-- Concrete BIP341 key-path verification shares the exact fixture transaction
and amount with script-path and witness-v0 execution. -/
def checkCoreFixtureKeyPath (fixture : CoreFixtureTransaction) : CoreKeyPathChecker :=
  checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr
    { transaction := fixture.spend, spentOutputs := fixture.spentOutputs, inputIndex := fixture.inputIndex }

end LeanMiniscript.Extraction
