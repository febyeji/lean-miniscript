import LeanMiniscript.Script.Syntax
import LeanMiniscript.Bitcoin.TaprootSighash

namespace LeanMiniscript.Script

/-- A stack element is a byte array.
    Bitcoin Script uses byte arrays for all stack operations. -/
abbrev StackElement := ByteArray

/-- The main and alt stacks. -/
abbrev Stack := List StackElement

/-- Bitcoin's combined main/alternate stack limit, also applied to the initial
    Tapscript argument stack. -/
def maxStackSize : Nat := 1000

/-- Maximum byte length of an initial witness argument or Script push. -/
def maxScriptElementSize : Nat := 520

/-- Script verification flags that affect execution semantics. -/
structure ScriptFlags where
  /-- Require minimal IF/NOTIF arguments for witness-v0 execution. Tapscript
      enforces the same encoding as a consensus rule independently of flags. -/
  minimalIf : Bool := true
  /-- `SCRIPT_VERIFY_MINIMALDATA`: require minimal Script-number operands. -/
  minimalData : Bool := true
  /-- BIP 147: Require dummy element for CHECKMULTISIG to be null -/
  nullDummy : Bool := true
  /-- `SCRIPT_VERIFY_NULLFAIL`: failed signature checks require empty signatures. -/
  nullFail : Bool := true
  /-- `SCRIPT_VERIFY_DERSIG`: require strict DER ECDSA signatures. -/
  derSig : Bool := false
  /-- `SCRIPT_VERIFY_LOW_S`: require DER signatures with a low S scalar. -/
  lowS : Bool := false
  /-- `SCRIPT_VERIFY_STRICTENC`: check DER, sighash types, and public-key format. -/
  strictEncoding : Bool := true
  /-- Witness-v0 policy requires compressed public keys when enabled. -/
  witnessPubKeyType : Bool := false
  /-- Reject unknown Tapscript public-key versions when enabled. -/
  discourageUpgradablePubKeyType : Bool := false
  /-- Policy flag rejecting active upgradeable NOP instructions. -/
  discourageUpgradableNops : Bool := false
  /-- `SCRIPT_VERIFY_CHECKLOCKTIMEVERIFY`: when off, the source-order runtime
      runs OP_CHECKLOCKTIMEVERIFY as OP_NOP. The evaluator always checks it. -/
  checkLockTimeVerify : Bool := true
  /-- `SCRIPT_VERIFY_CHECKSEQUENCEVERIFY`: when off, the source-order runtime
      runs OP_CHECKSEQUENCEVERIFY as OP_NOP. The evaluator always checks it. -/
  checkSequenceVerify : Bool := true
  /-- `SCRIPT_VERIFY_CONST_SCRIPTCODE`: in BASE, a signature opcode fails when
      FindAndDelete removes a signature from the script code. -/
  constScriptCode : Bool := false
  deriving Repr

/-- Script signature algorithms and opcode availability. Taproot key-path
    verification has no Script execution and is outside this type. -/
inductive SignatureVersion where
  | base
  | witnessV0
  | tapscript
  deriving Repr, DecidableEq, BEq

/-- Transaction context needed for signature verification and timelocks. -/
structure TxContext where
  /-- Signed transaction version used to activate BIP 68 relative locktimes. -/
  version : Int
  /-- Transaction locktime for OP_CHECKLOCKTIMEVERIFY -/
  locktime : Nat
  /-- Input sequence number for OP_CHECKSEQUENCEVERIFY -/
  sequence : Nat
  /-- Supplied hash for legacy/witness-v0 and abstract Tapscript contexts. -/
  sigHash : ByteArray
  /-- Execution signature version; independent of transaction version. -/
  sigVersion : SignatureVersion := .base
  /-- Optional transaction-derived Taproot/Tapscript signature hashing. -/
  taproot : Option Bitcoin.TaprootSigHashContext := none
  deriving Repr

/-- Derive timelock fields from the same transaction used for sighash.
    Script execution callers supply script-path metadata via the full witness. -/
def TxContext.fromTaproot (hashContext : Bitcoin.TaprootSigHashContext)
    (sigVersion : SignatureVersion := .tapscript) : Except Bitcoin.SighashError TxContext := do
  Bitcoin.validateTaprootContext hashContext
  return {
    version := hashContext.transaction.signedVersion
    locktime := hashContext.transaction.locktime.toNat
    sequence := (hashContext.transaction.inputs[hashContext.inputIndex]!).sequence.toNat
    sigHash := ByteArray.empty
    sigVersion := sigVersion
    taproot := some hashContext }

/-- The complete execution state of the Bitcoin Script interpreter. -/
structure ExecState where
  /-- Main data stack -/
  stack : Stack
  /-- Alternative stack -/
  altStack : Stack
  /-- Remaining script to execute -/
  script : Script
  /-- Program counter (index into original script) -/
  pc : Nat
  /-- Condition stack for IF/ELSE nesting (true = executing, false = skipping) -/
  condStack : List Bool
  /-- Verification flags -/
  flags : ScriptFlags
  /-- Transaction context -/
  txCtx : TxContext
  deriving Repr

/-- Script failures represented by the current semantics. Typed errors keep
    proofs independent of display strings and make case analysis exhaustive. -/
inductive ScriptError where
  | stackUnderflow
  | altStackUnderflow
  | stackSize
  | pushSize
  | scriptSize
  | opCount
  | cleanStack
  | evalFalse
  | scriptNumOverflow
  | scriptNumNonMinimal
  | minimalData
  | pubkeyCount
  | signatureCount
  | negativeLocktime
  | nullDummy
  | sigNullFail
  | sigDer
  | sigHighS
  | sigHashType
  | pubkeyType
  | witnessPubkeyType
  | schnorrSigSize
  | schnorrSigHashType
  | schnorrSig
  | tapscriptEmptyPubkey
  | tapscriptValidationWeight
  | tapscriptWitnessScript
  | tapscriptAnnex
  | tapscriptFlags
  | discourageUpgradablePubkeyType
  | badOpcode
  | opReturn
  | disabledOpcode
  | discourageUpgradableNops
  | tapscriptCheckMultiSig
  | equalVerify
  | numEqualVerify
  | checkSigVerify
  | checkMultiSigVerify
  | verify
  | checkSequenceVerify
  | checkLockTimeVerify
  | minimalIf
  | tapscriptMinimalIf
  | unbalancedConditional
  | sigFindAndDelete
  deriving Repr, DecidableEq, BEq

/-- Core's error for an `IllegalOpcode`: BAD_OPCODE for OP_VERIF and
OP_VERNOTIF, DISABLED_OPCODE for the disabled opcodes. -/
def IllegalOpcode.error (opcode : IllegalOpcode) : ScriptError :=
  if opcode.byte.toNat == 0x65 || opcode.byte.toNat == 0x66 then .badOpcode
  else .disabledOpcode

/-- Fixed main-stack inputs consumed or inspected by a modeled opcode.

    `OP_CHECKMULTISIG` and `OP_CHECKMULTISIGVERIFY` are the variable-arity
    opcodes in the current model, so they have no fixed requirement.
    Conditional delimiters and `OP_FROMALTSTACK` have fixed main-stack arity
    zero; their structural and alternate-stack requirements are modeled
    separately. -/
def Opcode.fixedMainStackInputs? : Opcode → Option Nat
  | .OP_NOP | .OP_RETURN | .OP_NOP1 | .OP_NOP4 | .OP_NOP5 | .OP_NOP6 |
      .OP_NOP7 | .OP_NOP8 | .OP_NOP9 | .OP_NOP10 => some 0
  | .OP_IF | .OP_NOTIF => some 1
  | .OP_ELSE | .OP_ENDIF => some 0
  | .OP_DEPTH => some 0
  | .OP_IFDUP | .OP_DROP | .OP_DUP => some 1
  | .OP_2DROP | .OP_2DUP | .OP_NIP | .OP_OVER | .OP_SWAP | .OP_TUCK | .OP_PICK | .OP_ROLL => some 2
  | .OP_TOALTSTACK => some 1
  | .OP_FROMALTSTACK => some 0
  | .OP_1ADD | .OP_1SUB | .OP_NEGATE | .OP_ABS => some 1
  | .OP_ADD | .OP_SUB | .OP_MIN | .OP_MAX | .OP_BOOLAND | .OP_BOOLOR => some 2
  | .OP_NOT | .OP_0NOTEQUAL => some 1
  | .OP_EQUAL | .OP_EQUALVERIFY | .OP_NUMEQUAL | .OP_NUMEQUALVERIFY => some 2
  | .OP_NUMNOTEQUAL | .OP_LESSTHAN | .OP_GREATERTHAN |
      .OP_LESSTHANOREQUAL | .OP_GREATERTHANOREQUAL => some 2
  | .OP_SHA256 | .OP_HASH256 | .OP_RIPEMD160 | .OP_HASH160 | .OP_SHA1 => some 1
  | .OP_CHECKSIG | .OP_CHECKSIGVERIFY => some 2
  | .OP_2ROT => some 6
  | .OP_2OVER | .OP_2SWAP => some 4
  | .OP_3DUP | .OP_ROT | .OP_WITHIN | .OP_CHECKSIGADD => some 3
  | .OP_CHECKMULTISIG | .OP_CHECKMULTISIGVERIFY => none
  | .OP_CHECKSEQUENCEVERIFY | .OP_CHECKLOCKTIMEVERIFY => some 1
  | .OP_VERIFY | .OP_SIZE => some 1

/-- Fixed arity only for opcodes available in this signature version.
    CHECKSIGADD outside Tapscript fails before any stack access. -/
def Opcode.activeFixedMainStackInputs? (opcode : Opcode)
    (version : SignatureVersion) : Option Nat :=
  match opcode with
  | .OP_CHECKSIGADD => if version ≠ .tapscript then none else some 3
  | _ => opcode.fixedMainStackInputs?

/-- Upgradeable NOPs controlled by DISCOURAGE_UPGRADABLE_NOPS policy. -/
def Opcode.isUpgradeableNop : Opcode → Bool
  | .OP_NOP1 | .OP_NOP4 | .OP_NOP5 | .OP_NOP6 |
      .OP_NOP7 | .OP_NOP8 | .OP_NOP9 | .OP_NOP10 => true
  | _ => false

/-- Modeled opcodes that decode both operands as Script
    numbers with the ordinary four-byte limit. -/
def Opcode.usesBinaryScriptNums : Opcode → Bool
  | .OP_ADD | .OP_SUB | .OP_MIN | .OP_MAX | .OP_BOOLAND | .OP_BOOLOR | .OP_NUMEQUAL | .OP_NUMEQUALVERIFY |
      .OP_NUMNOTEQUAL | .OP_LESSTHAN | .OP_GREATERTHAN |
      .OP_LESSTHANOREQUAL | .OP_GREATERTHANOREQUAL => true
  | _ => false

/-- Stack operations that decode a depth index after checking for two inputs. -/
def Opcode.usesStackIndex : Opcode → Bool
  | .OP_PICK | .OP_ROLL => true
  | _ => false

/-- Unary arithmetic operations that replace a four-byte Script number with
    the canonical encoding of their integer result. -/
def Opcode.usesUnaryArithmetic : Opcode → Bool
  | .OP_1ADD | .OP_1SUB | .OP_NEGATE | .OP_ABS => true
  | _ => false

/-- Timelock opcodes decode one Script number with the extended five-byte
    limit. -/
def Opcode.usesTimelockScriptNum : Opcode → Bool
  | .OP_CHECKSEQUENCEVERIFY | .OP_CHECKLOCKTIMEVERIFY => true
  | _ => false

/-- Final execution result. Small-step execution represents intermediate
    states with `ExecState` directly rather than as a final result variant. -/
inductive ExecResult where
  | success : Stack → Stack → ExecResult -- Script succeeded with final main and alt stacks
  | failure : ScriptError → ExecResult   -- Script failed with a modeled error
  deriving Repr

/-- Bitcoin's truthiness check: a byte array is true iff it is not all-zero
    after ignoring the sign bit of its final byte. This makes the empty vector,
    every all-zero vector, and negative zero (`00...80`) false. -/
def castToBool (b : StackElement) : Bool :=
  -- Check if any byte is nonzero (ignoring sign bit of last byte)
  if b.size == 0 then false
  else
    let lastIdx := b.size - 1
    -- Negative zero: only last byte is 0x80, rest are 0x00
    b.data.toList.zipIdx.any fun ⟨byte, i⟩ =>
      if i == lastIdx then byte != 0x00 && byte != 0x80
      else byte != 0x00

/-- The canonical "true" stack element (0x01). -/
def trueElement : StackElement := ⟨#[0x01]⟩

/-- The canonical "false" stack element (empty). -/
def falseElement : StackElement := ⟨#[]⟩

/-- Convert a Bool to a stack element. -/
def boolToElement (b : Bool) : StackElement :=
  if b then trueElement else falseElement

/-- Encode a nonnegative magnitude as little-endian base-256 bytes.
    The fuel argument makes the definition structurally recursive; using the
    magnitude itself as fuel is enough for every nonzero input. -/
def scriptNumMagnitudeBytesAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
      if n = 0 then
        []
      else
        UInt8.ofNat (n % 256) :: scriptNumMagnitudeBytesAux fuel (n / 256)

/-- Whether the most significant byte would be confused with a sign bit. -/
def scriptNumNeedsSignByte : List UInt8 → Bool
  | [] => false
  | [byte] => 128 ≤ byte.toNat
  | _ :: rest => scriptNumNeedsSignByte rest

/-- Set the sign bit on the most significant byte of a nonempty magnitude. -/
def scriptNumSetSignBit : List UInt8 → List UInt8
  | [] => []
  | [byte] => [UInt8.ofNat (byte.toNat + 128)]
  | byte :: rest => byte :: scriptNumSetSignBit rest

/-- Canonical Bitcoin Script numeric encoding.

    Numbers are little-endian signed magnitudes. Zero is the empty byte array;
    negative numbers set the high bit of the most significant byte, appending
    a sign byte when the magnitude already uses that bit. -/
def scriptNumBytes (n : Int) : List UInt8 :=
  if n = 0 then
    []
  else
    let magnitude := n.natAbs
    let bytes := scriptNumMagnitudeBytesAux magnitude magnitude
    let negative := n < 0
    if scriptNumNeedsSignByte bytes then
      bytes ++ [if negative then 0x80 else 0x00]
    else if negative then
      scriptNumSetSignBit bytes
    else
      bytes

/-- Canonical stack element produced by numeric pushes. -/
def scriptNum (n : Int) : StackElement :=
  ⟨(scriptNumBytes n).toArray⟩

/-- Canonical stack element for a natural number. -/
def scriptNat (n : Nat) : StackElement :=
  scriptNum n

/-- Ordinary arithmetic opcodes accept at most four encoded bytes. -/
def maxArithmeticScriptNumBytes : Nat := 4

/-- Exclusive upper bound for nonnegative values that fit the ordinary
    four-byte signed-magnitude Script-number domain. -/
def maxArithmeticScriptNatExclusive : Nat := 2147483648

/-- CLTV and CSV accept five-byte operands so unsigned 32-bit transaction
    fields remain representable. -/
def maxTimelockScriptNumBytes : Nat := 5

/-- Consensus limit for public keys consumed by legacy `OP_CHECKMULTISIG`. -/
def maxPubKeysPerMultiSig : Nat := 20

/-- Clear the sign bit on the most-significant byte of a little-endian signed
    magnitude. -/
def clearScriptNumSignBit : List UInt8 → List UInt8
  | [] => []
  | [last] => [UInt8.ofNat (last.toNat % 128)]
  | byte :: rest => byte :: clearScriptNumSignBit rest

/-- Decode an unsigned little-endian byte list. -/
def decodeUnsignedLEAux : List UInt8 → Nat → Nat
  | [], _ => 0
  | byte :: rest, place =>
      byte.toNat * place + decodeUnsignedLEAux rest (place * 256)

/-- Whether a nonempty signed-magnitude encoding has its sign bit set. -/
def scriptNumIsNegative (bytes : List UInt8) : Bool :=
  match bytes.reverse with
  | [] => false
  | last :: _ => 128 ≤ last.toNat

/-- Bitcoin Core's minimal signed-magnitude predicate. Empty bytes are the
    unique minimal zero. A zero-valued final byte is allowed only when the
    preceding byte needs protection from being interpreted as a sign bit. -/
def scriptNumIsMinimal (bytes : StackElement) : Bool :=
  match bytes.data.toList.reverse with
  | [] => true
  | last :: preceding =>
      if last.toNat % 128 != 0 then
        true
      else
        match preceding with
        | [] => false
        | previous :: _ => 128 ≤ previous.toNat

/-- Decode Bitcoin Script's little-endian signed-magnitude number format.

    Operand-size failure takes precedence over minimal-encoding failure, as in
    `CScriptNum`. When `requireMinimal` is false, redundant sign and zero bytes
    are accepted while the byte limit remains enforced. -/
def decodeScriptNum (bytes : StackElement) (requireMinimal : Bool)
    (maxBytes : Nat) : Except ScriptError Int :=
  if bytes.size > maxBytes then
    .error .scriptNumOverflow
  else if requireMinimal && !scriptNumIsMinimal bytes then
    .error .scriptNumNonMinimal
  else
    let encoded := bytes.data.toList
    let magnitude := decodeUnsignedLEAux (clearScriptNumSignBit encoded) 1
    if scriptNumIsNegative encoded then
      .ok (-Int.ofNat magnitude)
    else
      .ok (Int.ofNat magnitude)

/-- Proof-carrying guard for natural literals used by arithmetic opcodes.
    The bound states the intended signed range, while the decoder clause keeps
    the exact executable codec fact available under either minimal-data mode. -/
def ArithmeticScriptNatSafe (n : Nat) : Prop :=
  n < maxArithmeticScriptNatExclusive ∧
    decodeScriptNum (scriptNat n) false maxArithmeticScriptNumBytes =
      .ok (Int.ofNat n) ∧
    decodeScriptNum (scriptNat n) true maxArithmeticScriptNumBytes =
      .ok (Int.ofNat n)

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := by
  intro a b
  cases a <;> cases b
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · exact isFalse (by intro h; cases h)
  · exact isFalse (by intro h; cases h)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)

private def exceptOkDecidable {ε α : Type} [DecidableEq α]
    (result : Except ε α) (expected : α) : Decidable (result = .ok expected) := by
  cases result with
  | error error =>
      exact isFalse (by intro impossible; cases impossible)
  | ok actual =>
      by_cases equal : actual = expected
      · exact isTrue (by simp [equal])
      · exact isFalse (by simp [equal])

instance (n : Nat) : Decidable (ArithmeticScriptNatSafe n) := by
  unfold ArithmeticScriptNatSafe
  let relaxed := exceptOkDecidable
    (decodeScriptNum (scriptNat n) false maxArithmeticScriptNumBytes)
    (Int.ofNat n)
  let strict := exceptOkDecidable
    (decodeScriptNum (scriptNat n) true maxArithmeticScriptNumBytes)
    (Int.ofNat n)
  let decoded := @instDecidableAnd _ _ relaxed strict
  exact @instDecidableAnd _ _ (inferInstance) decoded

/-- Recover the exact arithmetic Script-number decode promised by the guard. -/
theorem ArithmeticScriptNatSafe.decode {n : Nat}
    (safe : ArithmeticScriptNatSafe n) (minimalData : Bool) :
    decodeScriptNum (scriptNat n) minimalData maxArithmeticScriptNumBytes =
      .ok (Int.ofNat n) := by
  cases minimalData
  · exact safe.2.1
  · exact safe.2.2

/-- Decode a four-byte stack index and reject negative or out-of-range values. -/
def decodeStackIndex (flags : ScriptFlags) (operand : StackElement) (depth : Nat) :
    Except ScriptError Nat := do
  let index ← decodeScriptNum operand flags.minimalData maxArithmeticScriptNumBytes
  if index < 0 ∨ depth ≤ index.toNat then .error .stackUnderflow
  else .ok index.toNat

/-- Successful index decoding guarantees an existing item at the selected depth. -/
theorem decodeStackIndex_ok_lt {flags : ScriptFlags} {operand : StackElement}
    {depth index : Nat} (decoded : decodeStackIndex flags operand depth = .ok index) :
    index < depth := by
  unfold decodeStackIndex at decoded
  cases number : decodeScriptNum operand flags.minimalData maxArithmeticScriptNumBytes with
  | error error =>
      simp only [number] at decoded
      change (Except.error error : Except ScriptError Nat) = .ok index at decoded
      contradiction
  | ok value =>
      simp only [number] at decoded
      change (if value < 0 ∨ depth ≤ value.toNat then .error .stackUnderflow
        else .ok value.toNat : Except ScriptError Nat) = .ok index at decoded
      split at decoded
      · contradiction
      · simp_all

/-- Decode the lower binary operand before the top operand. -/
def decodeBinaryScriptNums (flags : ScriptFlags) (top belowTop : StackElement) :
    Except ScriptError (Int × Int) := do
  let belowValue ← decodeScriptNum belowTop flags.minimalData
    maxArithmeticScriptNumBytes
  let topValue ← decodeScriptNum top flags.minimalData
    maxArithmeticScriptNumBytes
  pure (topValue, belowValue)

/-- Decode WITHIN's three operands in Core order: value, lower bound, upper
    bound. Both arguments and returned tuple use this model's top-first order,
    `(upper, lower, value)`. A decoder error stops before later operands. -/
def decodeWithinScriptNums (flags : ScriptFlags)
    (upperBytes lowerBytes valueBytes : StackElement) : Except ScriptError (Int × Int × Int) := do
  let value ← decodeScriptNum valueBytes flags.minimalData maxArithmeticScriptNumBytes
  let lower ← decodeScriptNum lowerBytes flags.minimalData maxArithmeticScriptNumBytes
  let upper ← decodeScriptNum upperBytes flags.minimalData maxArithmeticScriptNumBytes
  pure (upper, lower, value)

/-- Dynamically decoded legacy multisignature operands in top-first stack order.

    The count elements and any present dummy are consumed by `OP_CHECKMULTISIG`;
    `rest` remains below them. `none` records a missing dummy for its deferred
    stack-underflow check. Public keys and signatures retain the order in which
    the Bitcoin Core interpreter visits them from the top of the stack. -/
structure CheckMultiSigOperands where
  pubkeys : Stack
  signatures : Stack
  dummy : Option StackElement
  rest : Stack
  deriving Repr

/-- Decode the variable-size `OP_CHECKMULTISIG` stack frame.

    This follows Bitcoin Core's observable validation order: decode and bound
    the public-key count, require the public-key frame and signature-count
    element, decode and bound the signature count, then require the signature
    frame. A missing historical dummy is retained as `none`: Core checks it
    only after matching and NULLFAIL. The ordinary four-byte Script-number
    limit applies to both counts. -/
def decodeCheckMultiSigOperands (flags : ScriptFlags) (stack : Stack) :
    Except ScriptError CheckMultiSigOperands := do
  let (pubkeyCountBytes, afterPubkeyCount) ←
    match stack with
    | [] => .error .stackUnderflow
    | countBytes :: rest => .ok (countBytes, rest)
  let pubkeyCount ← decodeScriptNum pubkeyCountBytes flags.minimalData
    maxArithmeticScriptNumBytes
  if pubkeyCount < 0 then
    .error .pubkeyCount
  else if (maxPubKeysPerMultiSig : Int) < pubkeyCount then
    .error .pubkeyCount
  else
    let n := pubkeyCount.toNat
    if afterPubkeyCount.length < n + 1 then
      .error .stackUnderflow
    else
      let pubkeys := afterPubkeyCount.take n
      match afterPubkeyCount.drop n with
      | [] => .error .stackUnderflow
      | signatureCountBytes :: afterSignatureCount => do
          let signatureCount ← decodeScriptNum signatureCountBytes
            flags.minimalData maxArithmeticScriptNumBytes
          if signatureCount < 0 then
            .error .signatureCount
          else if pubkeyCount < signatureCount then
            .error .signatureCount
          else
            let k := signatureCount.toNat
            if afterSignatureCount.length < k then
              .error .stackUnderflow
            else
              let signatures := afterSignatureCount.take k
              match afterSignatureCount.drop k with
              | [] => .ok { pubkeys, signatures, dummy := none, rest := [] }
              | dummy :: rest => .ok { pubkeys, signatures, dummy := some dummy, rest }

theorem scriptNum_zero : scriptNum 0 = falseElement := by
  rfl

theorem scriptNum_one : scriptNum 1 = trueElement := by
  rfl

theorem scriptNum_128 : scriptNum 128 = ⟨#[0x80, 0x00]⟩ := by
  rfl

theorem scriptNum_neg_one : scriptNum (-1) = ⟨#[0x81]⟩ := by
  rfl

/-- Values below this threshold are block heights; values at or above it are
    Unix timestamps. This is Bitcoin Core's `LOCKTIME_THRESHOLD`. -/
def locktimeThreshold : Nat := 500000000

/-- The final input sequence disables transaction locktime. -/
def sequenceFinal : Nat := 4294967295

/-- BIP 68 flag that disables relative-locktime interpretation. -/
def sequenceLocktimeDisableFlag : Nat := 2147483648

/-- BIP 68 flag selecting 512-second units instead of block heights. -/
def sequenceLocktimeTypeFlag : Nat := 4194304

/-- BIP 68 mask retaining the low 16-bit relative-locktime value. -/
def sequenceLocktimeMask : Nat := 65535

/-- Whether a locktime is timestamp-based rather than height-based. -/
def locktimeIsTimestamp (locktime : Nat) : Bool :=
  locktimeThreshold ≤ locktime

/-- Whether the BIP 68 disable bit is set. The quotient formulation is the
    single-bit test used by Bitcoin Core, stated without fixing a machine-word
    representation for Script-number operands. -/
def sequenceDisableFlagSet (sequence : Nat) : Bool :=
  sequence / sequenceLocktimeDisableFlag % 2 == 1

/-- Whether the BIP 68 type bit selects 512-second intervals. -/
def sequenceTypeFlagSet (sequence : Nat) : Bool :=
  sequence / sequenceLocktimeTypeFlag % 2 == 1

/-- The consensus-enforced low 16-bit relative-locktime value. -/
def sequenceLocktimeValue (sequence : Nat) : Nat :=
  sequence % (sequenceLocktimeMask + 1)

/-- Bitcoin Core's BIP 65 `CheckLockTime` conditions for
    `OP_CHECKLOCKTIMEVERIFY`: matching height/time classes, an adequate
    transaction locktime, and a non-final sequence for the current input. -/
def locktimeSatisfied (required : Nat) (ctx : TxContext) : Prop :=
  locktimeIsTimestamp required = locktimeIsTimestamp ctx.locktime ∧
  required ≤ ctx.locktime ∧
  ctx.sequence ≠ sequenceFinal

instance (required : Nat) (ctx : TxContext) :
    Decidable (locktimeSatisfied required ctx) := by
  unfold locktimeSatisfied
  infer_instance

/-- Bitcoin Core's BIP 112 `OP_CHECKSEQUENCEVERIFY` conditions. An operand
    with the disable bit set is a forward-compatible NOP. Otherwise BIP 68
    requires transaction version 2 or later, an active input sequence, equal
    height/time types, and an adequate masked 16-bit relative-locktime value. -/
def sequenceSatisfied (required : Nat) (ctx : TxContext) : Prop :=
  sequenceDisableFlagSet required = true ∨
  ((2 : Int) ≤ ctx.version ∧
    sequenceDisableFlagSet ctx.sequence = false ∧
    sequenceTypeFlagSet required = sequenceTypeFlagSet ctx.sequence ∧
    sequenceLocktimeValue required ≤ sequenceLocktimeValue ctx.sequence)

instance (required : Nat) (ctx : TxContext) :
    Decidable (sequenceSatisfied required ctx) := by
  unfold sequenceSatisfied
  infer_instance

/-- Byte-array equality for stack elements, kept local to script-state
    predicates instead of introducing a global `BEq ByteArray` instance. -/
def stackElementEq (x y : StackElement) : Bool :=
  x.data == y.data

/-- MINIMALIF accepts only the canonical false and true stack elements as
    OP_IF/OP_NOTIF arguments. -/
def minimalIfArg (b : StackElement) : Bool :=
  stackElementEq b falseElement || stackElementEq b trueElement

/-- Whether an IF-like opcode argument satisfies the rules for its signature
    version. Base Script does not apply MINIMALIF, witness-v0 applies the
    verification flag, and Tapscript enforces canonical false/true as a
    flag-independent consensus rule. -/
def minimalIfSatisfied (flags : ScriptFlags) (version : SignatureVersion)
    (b : StackElement) : Prop :=
  match version with
  | .base => True
  | .witnessV0 => flags.minimalIf = false ∨ minimalIfArg b = true
  | .tapscript => minimalIfArg b = true

instance (flags : ScriptFlags) (version : SignatureVersion) (b : StackElement) :
    Decidable (minimalIfSatisfied flags version b) := by
  unfold minimalIfSatisfied
  cases version <;> infer_instance

/-- A canonical false or true encoding satisfies MINIMALIF in every signature
    version and under every flag set. -/
theorem minimalIfSatisfied_of_arg (flags : ScriptFlags)
    (version : SignatureVersion) {b : StackElement}
    (minimal : minimalIfArg b = true) :
    minimalIfSatisfied flags version b := by
  cases version <;> simp [minimalIfSatisfied, minimal]

/-- Bitcoin Core distinguishes the witness-v0 policy failure from the
    Tapscript consensus failure. Base execution never reaches this error. -/
def minimalIfError : SignatureVersion → ScriptError
  | .tapscript => .tapscriptMinimalIf
  | .base | .witnessV0 => .minimalIf

/-- Whether the legacy CHECKMULTISIG dummy argument satisfies NULLDUMMY. -/
def nullDummySatisfied (flags : ScriptFlags) (dummy : StackElement) : Prop :=
  flags.nullDummy = false ∨ stackElementEq dummy falseElement = true

instance (flags : ScriptFlags) (dummy : StackElement) :
    Decidable (nullDummySatisfied flags dummy) := by
  unfold nullDummySatisfied
  infer_instance

/-- Whether signatures satisfy NULLFAIL after their cryptographic check fails.
    With the flag disabled any signatures are permitted; with it enabled every
    supplied signature must be the empty byte vector. -/
def nullFailSatisfied (flags : ScriptFlags) (signatures : List StackElement) : Prop :=
  flags.nullFail = false ∨ ∀ signature ∈ signatures, signature.size = 0

instance (flags : ScriptFlags) (signatures : List StackElement) :
    Decidable (nullFailSatisfied flags signatures) := by
  unfold nullFailSatisfied
  infer_instance

/-- The canonical empty signature always satisfies NULLFAIL. -/
theorem falseElement_nullFailSatisfied (flags : ScriptFlags) :
    nullFailSatisfied flags [falseElement] := by
  right
  intro signature member
  simp only [List.mem_singleton] at member
  subst signature
  rfl

theorem falseElement_minimalIfArg : minimalIfArg falseElement = true :=
  by decide

theorem trueElement_minimalIfArg : minimalIfArg trueElement = true :=
  by decide

/-- A concrete non-minimal truthy element used by MINIMALIF regression tests. -/
def nonMinimalTruthyElement : StackElement := ⟨#[0x02]⟩

theorem nonMinimalTruthyElement_truthy :
    castToBool nonMinimalTruthyElement = true := by
  decide

theorem nonMinimalTruthyElement_not_minimalIfArg :
    minimalIfArg nonMinimalTruthyElement = false := by
  decide

/-- Digest and signature callbacks for Script. The evaluator supplies the
operands after parsing and preserves multisig matching order. -/
structure CryptoOracle where
  sha256 : StackElement → StackElement
  hash256 : StackElement → StackElement
  ripemd160 : StackElement → StackElement
  hash160 : StackElement → StackElement
  checkSig : StackElement → StackElement → ByteArray → Bool
  checkSchnorrSig : StackElement → StackElement → ByteArray → Bool

/-- Cryptographic operations used by the relational semantics. A native
spend selects the oracle of its transaction, input, amount and scriptCode. -/
class PrimitiveModel where
  oracle : CryptoOracle

namespace Abstract
/-- Abstract SHA256 function.
    Opaque in the formal model — we only reason about its properties. -/
opaque sha256 (x : StackElement) : StackElement

/-- Abstract HASH256 function (SHA256 ∘ SHA256).
    Opaque in the formal model — we only reason about its properties. -/
opaque hash256 (x : StackElement) : StackElement

/-- Abstract RIPEMD160 function.
    Opaque in the formal model — we only reason about its properties. -/
opaque ripemd160 (x : StackElement) : StackElement

/-- Abstract HASH160 function (RIPEMD160 ∘ SHA256).
    Opaque in the formal model — we only reason about its properties. -/
opaque hash160 (x : StackElement) : StackElement

/-- Abstract signature verification.
    In formal proofs we treat this as an opaque predicate.
    Returns true iff the signature is valid for the given key and sighash. -/
opaque checkSig (sig : StackElement) (pubkey : StackElement) (sigHash : ByteArray) : Bool

/-- BIP340 cryptographic boundary, separate from ECDSA. The byte and
    signature-version rules are executable in `SignatureChecks`. -/
opaque checkSchnorrSig (sig : StackElement) (pubkey : StackElement)
    (sigHash : ByteArray) : Bool

end Abstract

/-- Default interpretation for callers using the abstract Script model. -/
instance (priority := low) abstractPrimitives : PrimitiveModel where
  oracle := {
    sha256 := Abstract.sha256
    hash256 := Abstract.hash256
    ripemd160 := Abstract.ripemd160
    hash160 := Abstract.hash160
    checkSig := Abstract.checkSig
    checkSchnorrSig := Abstract.checkSchnorrSig }

abbrev sha256 [m : PrimitiveModel] := m.oracle.sha256
abbrev hash256 [m : PrimitiveModel] := m.oracle.hash256
abbrev ripemd160 [m : PrimitiveModel] := m.oracle.ripemd160
abbrev hash160 [m : PrimitiveModel] := m.oracle.hash160
abbrev checkSig [m : PrimitiveModel] := m.oracle.checkSig
abbrev checkSchnorrSig [m : PrimitiveModel] := m.oracle.checkSchnorrSig

end LeanMiniscript.Script
