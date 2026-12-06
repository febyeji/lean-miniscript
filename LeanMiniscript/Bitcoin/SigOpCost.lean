import LeanMiniscript.Bitcoin.Transaction
import LeanMiniscript.Bitcoin.ScriptBytes
import LeanMiniscript.Script.ScriptCode
import LeanMiniscript.Extraction.BitcoinCoreVerification

/-!
# Bitcoin Transaction and Block Sigop Cost Accounting (BIP16, BIP141, BIP341)

Executable specification of Bitcoin Core's consensus sigop counting and cost
aggregation (`src/script/script.cpp`, `src/script/interpreter.cpp`,
`src/consensus/tx_verify.cpp`, `src/consensus/consensus.h`).

Legacy and P2SH sigops are weighted by `witnessScaleFactor = 4`; witness-v0
sigops (native or P2SH-wrapped P2WPKH/P2WSH) are weighted by `1`; witness-v1
(Taproot / BIP341) and all higher witness versions incur `0` block sigop cost
(Tapscript instead enforces a per-input validation-weight budget).
-/

namespace LeanMiniscript.Bitcoin.SigOpCost

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

/-- Witness discount scale factor (`WITNESS_SCALE_FACTOR` in `consensus.h`). -/
def witnessScaleFactor : Nat := 4

/-- Upper bound on public keys in a legacy/v0 multisig (`MAX_PUBKEYS_PER_MULTISIG`). -/
def maxPubKeysPerMultisig : Nat := 20

/-- Maximum consensus sigop cost per block (`MAX_BLOCK_SIGOPS_COST` in `consensus.h`). -/
def maxBlockSigOpsCost : Nat := 80_000

/-- 32 zero bytes representing the null transaction ID of a coinbase outpoint. -/
def nullTxid : ByteArray := ⟨Array.replicate 32 0⟩

/-- Bitcoin Core's `COutPoint::IsNull()`: 32 zero bytes and index `0xffffffff`. -/
def isNullOutPoint (outpoint : OutPoint) : Bool :=
  outpoint.txid == nullTxid && outpoint.index == 0xffffffff

/-- Bitcoin Core's `CTransaction::IsCoinBase()`. -/
def isCoinBase (tx : Transaction) : Bool :=
  if h : tx.inputs.size = 1 then
    isNullOutPoint tx.inputs[0].previousOutput
  else false

/-- Native witness-v1 Taproot output (`OP_1 <32-byte x-only key>`). -/
def p2tr (xOnlyKey : ByteArray) : ByteArray :=
  ⟨#[0x51, 0x20]⟩ ++ xOnlyKey

/-- Sigop contribution of a single decoded opcode given the immediately
preceding opcode (`CScript::GetSigOpCount` loop body). -/
def sigOpContribution (accurate : Bool) (lastOpcode : UInt8) (opcode : UInt8) : Nat :=
  if opcode == 0xac || opcode == 0xad then 1
  else if opcode == 0xae || opcode == 0xaf then
    if accurate && 0x51 ≤ lastOpcode.toNat && lastOpcode.toNat ≤ 0x60 then
      lastOpcode.toNat - 0x50
    else maxPubKeysPerMultisig
  else 0

/-- Fuel-bounded GetOp scan for `CScript::GetSigOpCount(bool fAccurate)`.
Stops at script end or on the first malformed/truncated push, matching Core. -/
def getSigOpCountLoop (accurate : Bool) (script : ByteArray) :
    Nat → Nat → UInt8 → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, offset, lastOpcode, acc =>
      if offset ≥ script.size then acc
      else match readCoreRawInstruction script offset with
        | .error _ => acc
        | .ok inst =>
            getSigOpCountLoop accurate script fuel inst.nextOffset inst.opcode
              (acc + sigOpContribution accurate lastOpcode inst.opcode)

/-- Bitcoin Core's `CScript::GetSigOpCount(bool fAccurate)`. -/
def getSigOpCount (accurate : Bool) (script : ByteArray) : Nat :=
  getSigOpCountLoop accurate script (script.size + 1) 0 0xff 0

/-- Walk a push-only `scriptSig` via Core's `GetOp`, returning the final pushed
item (`vData` in Core's `CScript::GetSigOpCount(const CScript&)` and
`CountWitnessSigOps`). Returns `none` if `scriptSig` contains an opcode
`> OP_16` (`0x60`) or a malformed push. An empty `scriptSig` yields
`some ByteArray.empty`. -/
def lastPushLoop (bytes : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, _ => none
  | fuel + 1, offset, lastData =>
      if offset ≥ bytes.size then some lastData
      else match readCoreRawInstruction bytes offset with
        | .error _ => none
        | .ok inst =>
            if inst.opcode.toNat > 0x60 then none
            else lastPushLoop bytes fuel inst.nextOffset inst.payload

/-- Extract the final pushed redeem script from a push-only `scriptSig`. -/
def lastPushOfPushOnly? (scriptSig : ByteArray) : Option ByteArray :=
  lastPushLoop scriptSig (scriptSig.size + 1) 0 ByteArray.empty

/-- P2SH redeem-script sigop count for a `scriptSig` spending a P2SH output:
accurate sigop count of the final pushed item if `scriptSig` is push-only,
otherwise `0`. -/
def getP2SHSigOpCount (scriptSig : ByteArray) : Nat :=
  match lastPushOfPushOnly? scriptSig with
  | some redeemScript => getSigOpCount true redeemScript
  | none => 0

/-- Bitcoin Core's `CScript::GetSigOpCount(const CScript& scriptSig)` overload. -/
def getScriptSigOpCountP2SH (scriptPubKey scriptSig : ByteArray) : Nat :=
  if coreScriptIsP2SH scriptPubKey then
    getP2SHSigOpCount scriptSig
  else
    getSigOpCount true scriptPubKey

/-- Bitcoin Core's `WitnessSigOps(int witversion, witprogram, witness)`:
- v0 + 20 bytes (P2WPKH) → `1`
- v0 + 32 bytes (P2WSH) → accurate sigop count of `witness.getLast?` (or `0` if empty)
- v1+ (including Taproot / BIP341) and other lengths → `0`. -/
def witnessSigOps (version : Nat) (program : ByteArray) (witness : List ByteArray) : Nat :=
  if version = 0 then
    if program.size = 20 then 1
    else if program.size = 32 then
      match witness.getLast? with
      | some witnessScript => getSigOpCount true witnessScript
      | none => 0
    else 0
  else 0

/-- Bitcoin Core's `CountWitnessSigOps(scriptSig, scriptPubKey, witness, flags)`.
Checks `flags.witness`, then inspects a native witness program in `scriptPubKey`,
or a P2SH-wrapped witness program in push-only `scriptSig` when `flags.p2sh` is
set and `scriptPubKey` is P2SH. -/
def countWitnessSigOps (scriptSig scriptPubKey : ByteArray)
    (witness : List ByteArray) (flags : CoreVerificationFlags) : Nat :=
  if !flags.witness then 0
  else match decodeCoreWitnessProgram? scriptPubKey with
    | some (version, program) => witnessSigOps version program witness
    | none =>
        if flags.p2sh && coreScriptIsP2SH scriptPubKey then
          match lastPushOfPushOnly? scriptSig with
          | some redeemScript =>
              match decodeCoreWitnessProgram? redeemScript with
              | some (version, program) => witnessSigOps version program witness
              | none => 0
          | none => 0
        else 0

/-- Bitcoin Core's `GetLegacySigOpCount(tx)`: inaccurate sigop counts across
all input `scriptSig`s and output `scriptPubKey`s. -/
def getLegacySigOpCount (tx : Transaction) : Nat :=
  (tx.inputs.toList.map (fun txin => getSigOpCount false txin.scriptSig)).sum +
  (tx.outputs.toList.map (fun txout => getSigOpCount false txout.scriptPubKey)).sum

/-- P2SH sigop contribution for a single input/prevout pair. -/
def getInputP2SHSigOpCount (scriptSig scriptPubKey : ByteArray) : Nat :=
  if coreScriptIsP2SH scriptPubKey then getP2SHSigOpCount scriptSig else 0

/-- Bitcoin Core's `GetP2SHSigOpCount(tx, inputs)`: raw sum of P2SH redeem-script
sigops across all inputs of a non-coinbase transaction (`0` for coinbase).
Callers enforcing consensus prevout completeness should use
`getTransactionSigOpCost?` or `blockSigOpCostOk`. -/
def getP2SHSigOpCountTx (tx : Transaction) (prevouts : Array TxOutput) : Nat :=
  if isCoinBase tx then 0
  else
    ((List.range tx.inputs.size).map fun i =>
      match tx.inputs[i]?, prevouts[i]? with
      | some txin, some prevout => getInputP2SHSigOpCount txin.scriptSig prevout.scriptPubKey
      | _, _ => 0).sum

/-- Raw total witness sigop count across all inputs of a non-coinbase
transaction (`0` for coinbase). Callers enforcing consensus prevout completeness
should use `getTransactionSigOpCost?` or `blockSigOpCostOk`. -/
def getWitnessSigOpCountTx (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags) : Nat :=
  if isCoinBase tx then 0
  else
    ((List.range tx.inputs.size).map fun i =>
      match tx.inputs[i]?, prevouts[i]? with
      | some txin, some prevout =>
          countWitnessSigOps txin.scriptSig prevout.scriptPubKey (witnesses[i]?.getD []) flags
      | _, _ => 0).sum

/-- Prevout-completeness check matching `verifyTransactionInput` and Bitcoin Core's
`consensus/tx_verify.cpp` requirement that every non-coinbase input has a spent
prevout coin (`prevouts.size == tx.inputs.size`). Coinbase transactions do not
spend prevouts. -/
def txPrevoutsComplete (tx : Transaction) (prevouts : Array TxOutput) : Bool :=
  isCoinBase tx || prevouts.size == tx.inputs.size

/-- Every transaction in a block satisfies `txPrevoutsComplete`. -/
def blockPrevoutsComplete (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput) : Bool :=
  txs.all (fun tx => txPrevoutsComplete tx (prevoutsFor tx))

/-- Raw Bitcoin Core `GetTransactionSigOpCost(tx, inputs, flags)`:
- Legacy sigops weighted by `witnessScaleFactor` (4)
- For coinbase transactions, returns immediately
- For non-coinbase transactions, adds P2SH sigops weighted by `witnessScaleFactor`
  (when `flags.p2sh` is set) plus witness sigops weighted by `1`.
Use `getTransactionSigOpCost?` to enforce `txPrevoutsComplete`. -/
def getTransactionSigOpCost (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags) : Nat :=
  let legacyCost := witnessScaleFactor * getLegacySigOpCount tx
  if isCoinBase tx then legacyCost
  else
    let p2shCost := if flags.p2sh then witnessScaleFactor * getP2SHSigOpCountTx tx prevouts else 0
    let witnessCost := getWitnessSigOpCountTx tx prevouts witnesses flags
    legacyCost + p2shCost + witnessCost

/-- Checked Bitcoin Core `GetTransactionSigOpCost(tx, inputs, flags)`:
returns `none` when a non-coinbase transaction does not provide one prevout per
input (`prevouts.size ≠ tx.inputs.size`), preventing silent omission of P2SH or
witness sigops. -/
def getTransactionSigOpCost? (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags) : Option Nat :=
  if txPrevoutsComplete tx prevouts then
    some (getTransactionSigOpCost tx prevouts witnesses flags)
  else
    none

/-- Raw block-level sigop cost: sum of `getTransactionSigOpCost` over all block
transactions. Use `getBlockSigOpCost?` / `blockSigOpCostOk` to enforce prevout
completeness. -/
def getBlockSigOpCost (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) : Nat :=
  (txs.map (fun tx => getTransactionSigOpCost tx (prevoutsFor tx) (witnessesFor tx) flags)).sum

/-- Checked block-level sigop cost: folds `getTransactionSigOpCost?` across `txs`,
returning `none` if any non-coinbase transaction has incomplete prevouts. -/
def getBlockSigOpCost? (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) : Option Nat :=
  match txs with
  | [] => some 0
  | tx :: rest =>
      match getTransactionSigOpCost? tx (prevoutsFor tx) (witnessesFor tx) flags with
      | none => none
      | some txCost =>
          match getBlockSigOpCost? rest prevoutsFor witnessesFor flags with
          | none => none
          | some restCost => some (txCost + restCost)

/-- Block consensus sigop cost predicate: requires complete prevouts for every
non-coinbase transaction and total sigop cost `≤ MAX_BLOCK_SIGOPS_COST`. -/
def blockSigOpCostOk (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) : Prop :=
  ∃ cost,
    getBlockSigOpCost? txs prevoutsFor witnessesFor flags = some cost ∧
    cost ≤ maxBlockSigOpsCost

end LeanMiniscript.Bitcoin.SigOpCost
