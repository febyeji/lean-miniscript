import LeanMiniscript.Extraction.ScriptEquivalence
import LeanMiniscript.Extraction.TaprootTransaction
import LeanMiniscript.Extraction.TransactionSignatures

namespace LeanMiniscript.Extraction

open LeanMiniscript.Bitcoin LeanMiniscript.Script

/-- Context construction can fail before VerifyScript has a script verdict. -/
inductive TransactionVerificationError where
  | context (reason : SighashError)
  | verification (reason : CoreVerificationError)
  deriving Repr, DecidableEq, BEq

/-- Verify one input using its scriptSig and the scriptPubKey and amount of
its indexed prevout. The caller supplies the spent outputs in input order
and the wire-order witness for this input. -/
def verifyTransactionInput (flags : CoreVerificationFlags) (tx : Transaction)
    (spent : Array TxOutput) (index : Nat) (witness : List ByteArray) :
    Except TransactionVerificationError Unit := do
  let signing : TaprootSigHashContext := { transaction := tx, spentOutputs := spent, inputIndex := index }
  let ctx ← (TxContext.fromTaproot signing .base).mapError .context
  let prevout := spent[index]!
  (typedVerifyScript flags ctx (transactionSignatureOracle tx index prevout.amount)
    (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr signing)
    tx.inputs[index]!.scriptSig prevout.scriptPubKey witness).mapError .verification

end LeanMiniscript.Extraction
