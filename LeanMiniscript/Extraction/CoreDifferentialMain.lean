import LeanMiniscript.Extraction.BitcoinCoreFixtures
import LeanMiniscript.Extraction.TransactionVerification

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

namespace LeanMiniscript.Extraction.CoreDifferential

-- Bit positions in f13ae519's script_verify_flag_name.
private def flagNames := ["P2SH", "STRICTENC", "DERSIG", "LOW_S", "NULLDUMMY", "SIGPUSHONLY",
  "MINIMALDATA", "DISCOURAGE_UPGRADABLE_NOPS", "CLEANSTACK", "CHECKLOCKTIMEVERIFY",
  "CHECKSEQUENCEVERIFY", "WITNESS", "DISCOURAGE_UPGRADABLE_WITNESS_PROGRAM", "MINIMALIF",
  "NULLFAIL", "WITNESS_PUBKEYTYPE", "CONST_SCRIPTCODE", "TAPROOT",
  "DISCOURAGE_UPGRADABLE_TAPROOT_VERSION", "DISCOURAGE_OP_SUCCESS", "DISCOURAGE_UPGRADABLE_PUBKEYTYPE"]

private def bytes (s : String) : Except String ByteArray := do
  if s == "-" then return .empty
  let some raw := decodeHexChars? s.toList | throw "invalid hex"
  return ⟨raw.toArray⟩

def verdict (line : String) : Except String String := do
  let mask :: amount :: sig :: pub :: witness := line.trimAscii.toString.splitOn " "
    | throw "expected mask, amount, scriptSig and scriptPubKey"
  let some mask := mask.toNat? | throw "invalid flags"
  let some value := amount.toNat? | throw "invalid amount"
  if value > 2100000000000000 || mask ≥ 2^flagNames.length then throw "out-of-range fixture header"
  if (mask.testBit 8 && !mask.testBit 11) || (mask.testBit 11 && !mask.testBit 0) then
    throw "inadmissible VerifyScript flags"
  let names := flagNames.zipIdx.filterMap fun (name, bit) => if mask.testBit bit then some name else none
  let f := coreFixtureTransaction (← bytes sig) (← bytes pub) value.toUInt64
  match verifyTransactionInput (coreVerificationFlagsForFixture names) f.spend f.spentOutputs 0
      (← witness.mapM bytes) with
  | .ok () => return "OK"
  | .error (.verification e) => return e.coreTag coreScriptErrorTag
  | .error (.context e) => throw s!"fixture context failed: {repr e}"

end LeanMiniscript.Extraction.CoreDifferential

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match CoreDifferential.verdict line with
    | .ok tag => output.putStrLn tag
    | .error e => throw (IO.userError e)
