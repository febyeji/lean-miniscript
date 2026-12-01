import LeanMiniscript.Extraction.LegacyKeySpendProofs
import LeanMiniscript.Extraction.WitnessMaterialProofs

/-! Project extension outside BIP379, using rust-miniscript adf262b Legacy
and BareCtx. Each target has four whole-profile obligations. The PK subcase
uses exactly the same propositions with its fragment domain restricted. -/

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction
open LeanMiniscript.Properties LeanMiniscript.Psbt

structure Spend (t : Target) (root : CoreFragment) where
  compiled : Compiled t root
  tx : Transaction
  i : Fin tx.inputs.size
  amount : UInt64
  flags : CoreVerificationFlags
  env : SatEnv

def Spend.context {t root} (s : Spend t root) : TxContext :=
  { version := s.tx.signedVersion, locktime := s.tx.locktime.toNat,
    sequence := s.tx.inputs[s.i.val].sequence.toNat, sigHash := ByteArray.empty }

abbrev Spend.oracles {t root} (s : Spend t root) :=
  transactionSignatureOracle s.tx s.i.val s.amount

def Spend.scriptSig {t root} (s : Spend t root) (args : Witness) : ByteArray :=
  serializeArguments (t.arguments s.compiled.bytes args)

def Spend.verdict {t root} (s : Spend t root) (key : CoreKeyPathChecker) (args : Witness) :=
  coreVerifyScript s.flags s.context s.oracles key (s.scriptSig args) (t.output s.compiled.bytes) []

/-- The fixed PSBT serializer and the selected flags determine which
argument vectors have legal push encodings. P2SH needs a second slot for
the outer digest comparison. -/
def Spend.Framed {t root} (s : Spend t root) (args : Witness) : Prop :=
  Framing s.flags (t.arguments s.compiled.bytes args) ∧ (t = .p2sh → args.length + 2 ≤ 1000)

/-- Script and transaction conditions independent of the resulting verdict.
The locktime checks use the same input as the BASE signer. -/
structure Run {t root} (s : Spend t root) : Prop where
  transaction : s.env.txCtx = s.context
  admissible : s.flags.Admissible
  p2sh : t = .p2sh → s.flags.p2sh = true
  locktime : s.flags.script.checkLockTimeVerify = true ∧ s.flags.script.checkSequenceVerify = true
  typedKeys : root.NoDuplicateKeys
  malleability : ∃ m, HasMalleability .p2wsh root m ∧ m.nonMalleable = true ∧ m.s = true
  dissatisfactionOps : dissatisfactionOpsWithinLimit .p2wsh root = true
  signature : ∀ k ∈ root.keys, ∀ sig, s.env.signatureFor k = some sig →
    EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes sig k.bytes ∧
    checkSigEncodingFor s.flags.script .base sig k.bytes = .ok ()
  emptyEncoding : ∀ k ∈ root.keys, checkSigEncodingFor s.flags.script .base falseElement k.bytes = .ok ()
  scriptCode : ∀ sig, ((sig = falseElement ∧ s.flags.script.constScriptCode = true) ∨ ∃ k ∈ root.keys, s.env.signatureFor k = some sig) →
    coreFindAndDelete s.compiled.bytes (coreSignaturePush sig) = (s.compiled.bytes, 0)
  preimages : ∀ l ∈ root.hashLocks, ∀ b, s.env.preimageFor l = some b →
    WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b = true
  nonpreimages : ∀ l ∈ root.hashLocks, (s.env.nonPreimageFor l).size = 32 ∧
    WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l (s.env.nonPreimageFor l) = false

/-- An opcode-boundary OP_0 is the push of the empty signature. The zero
inside the one-byte push survives both deletions. -/
example : coreFindAndDelete ⟨#[0x00, 0x01, 0x00, 0x00]⟩ (coreSignaturePush falseElement) =
    (⟨#[0x01, 0x00]⟩, 2) := by decide

/-- An empty BASE signature fails on every post-deletion scriptCode. -/
theorem Run.emptyCheck {t root} {s : Spend t root} (run : Run s) (k : PubKey)
    (mem : k ∈ root.keys) :
    pkCheck s.flags.script s.context s.oracles s.compiled.bytes falseElement k.bytes = .ok false := by
  cases del : coreFindAndDelete s.compiled.bytes (coreSignaturePush falseElement) with
  | mk bytes n =>
    have guard : ¬(0 < n ∧ s.flags.script.constScriptCode = true) := by
      rintro ⟨pos, on⟩
      have clean := run.scriptCode _ (.inl ⟨rfl, on⟩)
      rw [del] at clean
      have eq := congrArg Prod.snd clean
      exact (Nat.ne_of_gt pos) eq
    simp only [pkCheck, del, Bool.and_eq_true, decide_eq_true_eq, if_neg guard]
    exact checkSigWithEncoding_empty (ctx := s.context) (run.emptyEncoding k mem) rfl

/-- Policy premises for the uniqueness claim on a fixed redeem script.
The competitor must use the same canonical push serializer. -/
structure StandardCanonical {t root} (s : Spend t root) (args : Witness) : Prop where
  bareTemplate : t = .bare → bareStandardTemplate root = true
  scriptSigSize : (s.scriptSig args).size ≤ 1650
  cleanStack : s.flags.cleanStack = true
  minimalData : s.flags.script.minimalData = true
  nullDummy : s.flags.script.nullDummy = true
  strictEnc : s.flags.script.strictEncoding = true
  lowS : s.flags.script.lowS = true
  nullFail : s.flags.script.nullFail = true
  constScriptCode : s.flags.script.constScriptCode = true

/-- Disclosed signatures and preimages and the fixed key and preimage
openings are assumptions on the competing bytes for this transaction. -/
structure Reuse {t root} (s : Spend t root) (args other : Witness) : Prop where
  signature : ∀ b ∈ other, ∀ k ∈ root.keys,
    EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes b k.bytes → b ∈ args
  uniqueKey : ∀ b ∈ other, ∀ k ∈ root.keys, ∀ j ∈ root.keys,
    EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes b k.bytes →
    EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes b j.bytes → k = j
  opening : ∀ b ∈ other, ∀ l ∈ root.hashLocks,
    WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b = true →
    b ∈ args ∧ s.env.preimageFor l = some b
  keyHash : ∀ b ∈ other, ∀ k ∈ root.keys, LeanHash160.hash160 b = LeanHash160.hash160 k.bytes → b = k.bytes
  disjoint : ∀ b ∈ args, ∀ l ∈ root.hashLocks, s.env.preimageFor l = some b →
    ∀ k ∈ root.keys, ¬EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes b k.bytes

inductive Property where
  | satisfaction | dissatisfaction | standardCanonicalNonMalleability | resourceLimits
  deriving DecidableEq, Repr

def Claim {t root} (s : Spend t root) (key : CoreKeyPathChecker) : Property → Prop
  | .satisfaction => ∀ args, s.Framed args → satisfyFinal root s.env = some args → s.verdict key args = .ok ()
  | .dissatisfaction => ∀ args, s.Framed args → dissatisfy root s.env = some args →
      s.verdict key args = .error (.script .evalFalse)
  | .standardCanonicalNonMalleability => ∀ args other,
      s.Framed args → s.Framed other → StandardCanonical s args → StandardCanonical s other →
      satisfyFinal root s.env = some args → Reuse s args other →
      s.verdict key other = .ok () → s.scriptSig other = s.scriptSig args
  | .resourceLimits => ∀ args, s.Framed args →
      (satisfy root s.env = some args ∨ dissatisfy root s.env = some args) →
      ∀ e, s.verdict key args = .error e → e.isResourceLimit = false

/-- A sequence of v:pk guards followed by a final pk. Each and_v compiles
its guard to the fused CHECKSIGVERIFY form. -/
def keyConjunction : List PubKey → PubKey → CoreFragment
  | [], last => .c (.pk_k last)
  | k :: ks, last => .and_v (.v (.c (.pk_k k))) (keyConjunction ks last)

/-- A threshold of CHECKSIG children. Each W child swaps its signature
above the running total before checking it. -/
def keyThreshold (k : Nat) (first : PubKey) (rest : List PubKey) : CoreFragment :=
  .thresh k (.c (.pk_k first) :: rest.map fun j => .s (.c (.pk_k j)))

/-- A short-circuit disjunction, trying each key until one signature succeeds. -/
def keyChoice : List PubKey → PubKey → CoreFragment
  | [], last => .c (.pk_k last)
  | k :: ks, last => .or_d (.c (.pk_k k)) (keyChoice ks last)

inductive Scope where
  | whole | pk | pkh | multi | conjunction | threshold | choice
  deriving DecidableEq, Repr

def Scope.includes : Scope → CoreFragment → Prop
  | .whole, _ => True
  | .pk, root => ∃ k, root = .c (.pk_k k)
  | .pkh, root => ∃ k, root = .c (.pk_h k)
  | .multi, root => ∃ k keys, root = .multi k keys
  | .conjunction, root => ∃ keys last, root = keyConjunction keys last
  | .threshold, root => ∃ k first ks, root = keyThreshold k first ks
  | .choice, root => ∃ ks last, root = keyChoice ks last

def Obligation (scope : Scope) (target : Target) (property : Property) : Prop :=
  ∀ root, scope.includes root → ∀ (s : Spend target root), Run s → ∀ key, Claim s key property

end LeanMiniscript.Miniscript.Legacy
