import LeanMiniscript.Extraction.GroupSignatureProofs
import LeanMiniscript.Extraction.MiniscriptObligations
import LeanMiniscript.Bitcoin.Ripemd160Proofs

namespace LeanMiniscript.Extraction.WitnessMaterial

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Miniscript

def digest (o : CryptoOracle) : HashLock → ByteArray → ByteArray
  | .sha256 _, b => o.sha256 b
  | .hash256 _, b => o.hash256 b
  | .ripemd160 _, b => o.ripemd160 b
  | .hash160 _, b => o.hash160 b

def opens (o : CryptoOracle) (lock : HashLock) (b : ByteArray) : Bool :=
  decide (b.size = 32 ∧ digest o lock b = lock.expected)

theorem transaction_digest (tx : Transaction) (i : Nat) (amount : UInt64)
    (v : SignatureVersion) (code : ByteArray) (l : HashLock) (b : ByteArray) :
    digest (transactionSignatureOracle tx i amount v code) l b =
      match l with
      | .sha256 _ => Sha256.digest b
      | .hash256 _ => Sha256.digest (Sha256.digest b)
      | .ripemd160 _ => Ripemd160.digest b
      | .hash160 _ => Ripemd160.digest (Sha256.digest b) := by
  cases l <;> simp [digest, transactionSignatureOracle, CryptoOracle.pureLeanHashes,
    Sha256.hash_eq, Ripemd160.hash_eq, Ripemd160.hash160_eq]

def signs (o : CryptoOracle) (ctx : TxContext) (b : ByteArray) (k : PubKey) : Bool :=
  verifySigFor o.checkSig o.checkSchnorrSig ctx b k.bytes

/-- Third-party signature material uses raw validity. Encoding is checked
separately when an opcode consumes a signature. -/
theorem witnessV0_signature_iff (tx : Transaction) (i : Nat) (amount : UInt64)
    (code sig : ByteArray) (key : PubKey) (ctx : TxContext) (version : ctx.sigVersion = .witnessV0) :
    let o := transactionSignatureOracle tx i amount .witnessV0 code
    verifySigFor o.checkSig o.checkSchnorrSig ctx sig key.bytes = true ↔
      sig.size ≠ 0 ∧ ∃ d, EcdsaTransaction.fields tx i amount .witnessV0 code
        (UInt32.ofNat sig[sig.size-1]!.toNat) = .ok d ∧
        Secp256k1.Group.EcdsaAccepts (sig.extract 0 (sig.size-1)) key.bytes d := by
  simp only [verifySigFor, checkedVerifySigFor, version]
  exact GroupSignature.ecdsa_check_iff ..

theorem tapscript_signature_iff (ctx : TxContext) (base : TaprootSigHashContext)
    (script sig : ByteArray) (leaf : UInt8) (pos : UInt32) (key : PubKey)
    (ecdsa : StackElement → StackElement → ByteArray → Bool)
    (version : ctx.sigVersion = .tapscript) (context : ctx.taproot = some base)
    (path : base.spendPath = .scriptPath script leaf pos) (width : key.bytes.size = 32) :
    verifySigFor ecdsa Schnorr.verify ctx sig key.bytes = true ↔
      sig.size ≠ 0 ∧ ∃ bytes,
        Bip341.signatureMessage base (if sig.size = 65 then sig[64]! else 0) = .ok bytes ∧
        Secp256k1.Group.SchnorrAccepts (sig.extract 0 64) key.bytes (taggedHash "TapSighash" bytes) := by
  by_cases empty : sig.size = 0
  · simp [verifySigFor, checkedVerifySigFor, version, empty]
  · have nonempty : sig ≠ ByteArray.empty := by rintro rfl; exact empty rfl
    simp only [verifySigFor, checkedVerifySigFor, version, width, empty, ↓reduceIte,
      signatureHashFor, context, path, Bip341.taprootSignatureHash_eq, beq_iff_eq]
    cases h : Bip341.signatureMessage base (if sig.size = 65 then sig[64]! else 0) <;>
      simp [Except.map, Secp256k1.Group.schnorr_sub_iff, nonempty]

private def disclosed (args : Witness) (b : ByteArray) : Bool :=
  args.any (fun a => decide (a = b))

private theorem disclosed_iff (args : Witness) (b : ByteArray) : disclosed args b = true ↔ b ∈ args := by
  simp [disclosed]

/-- Check the four disclosure rules on the actual candidate bytes. The
signature-origin rule also covers a new encoding of an existing signature. -/
def thirdPartyCheck (o : CryptoOracle) (ctx : TxContext) (root : CoreFragment)
    (args other : Witness) : Bool :=
  other.all fun b =>
    (root.keys.all fun first => root.keys.all fun second =>
      !(signs o ctx b first && signs o ctx b second) || decide (first = second)) &&
    (root.keys.all fun k => !signs o ctx b k || disclosed args b) &&
    (root.hashLocks.all fun l => !opens o l b || disclosed args b) &&
    (root.keys.all fun k => decide (o.hash160 b ≠ o.hash160 k.bytes ∨ b = k.bytes))

section

variable [PrimitiveModel]

/-- The minimum pointwise correspondence needed to transfer the material
checks to the existing abstract witness contract. -/
structure AgreesOn (o : CryptoOracle) (ctx : TxContext) (root : CoreFragment) (items : Witness) : Prop where
  signature : ∀ b ∈ items, ∀ k ∈ root.keys,
    signs o ctx b k = verifySigFor checkSig checkSchnorrSig ctx b k.bytes
  lock : ∀ b ∈ items, ∀ l ∈ root.hashLocks, opens o l b = true ↔ l.Matches b
  keyHash : ∀ b ∈ items, ∀ k ∈ root.keys, o.hash160 b = o.hash160 k.bytes ↔
    LeanMiniscript.Script.hash160 b = LeanMiniscript.Script.hash160 k.bytes

theorem agreesOn_of_refines {o : CryptoOracle} (refines : o.RefinesModel)
    (ctx root items) : AgreesOn o ctx root items := by
  obtain ⟨sha, double, ripemd, hash, ecdsa, schnorr⟩ := refines
  constructor
  · intro b _ k _
    simp only [signs, funext fun s => funext fun k => funext (ecdsa s k),
      funext fun s => funext fun k => funext (schnorr s k)]
  · intro b _ l _
    cases l <;> simp [opens, digest, HashLock.Matches, HashLock.digest, sha, double, ripemd, hash]
  · intro b _ k _
    rw [hash, hash]

theorem thirdParty_iff {o ctx root args other} (agree : AgreesOn o ctx root other) :
    thirdPartyCheck o ctx root args other = true ↔ ThirdPartyWitness root ctx args other := by
  simp only [thirdPartyCheck, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, disclosed_iff, ThirdPartyWitness]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb k hk j hj ne sk sj
      have distinct := (h b hb).1.1.1 k hk j hj
      rw [agree.signature b hb k hk, agree.signature b hb j hj, sk, sj] at distinct
      simp [ne] at distinct
    · intro b hb k hk sig
      have origin := (h b hb).1.1.2 k hk
      simpa [agree.signature b hb k hk, sig] using origin
    · intro b hb l hl hit
      have found := (agree.lock b hb l hl).mpr hit
      simpa [found] using (h b hb).1.2 l hl
    · intro b hb k hk same
      exact ((h b hb).2 k hk).resolve_left (not_not_intro ((agree.keyHash b hb k hk).mpr same))
  · rintro ⟨unique, sigOrigin, preimageOrigin, keyHash⟩ b hb
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k hk j hj
      rw [agree.signature b hb k hk, agree.signature b hb j hj]
      specialize unique b hb k hk j hj
      grind
    · intro k hk
      rw [agree.signature b hb k hk]
      specialize sigOrigin b hb k hk
      grind
    · intro l hl
      cases h : opens o l b with
      | false => exact .inl rfl
      | true => exact .inr (preimageOrigin b hb l hl ((agree.lock b hb l hl).mp h))
    · intro k hk
      by_cases h : o.hash160 b = o.hash160 k.bytes
      · exact .inr (keyHash b hb k hk ((agree.keyHash b hb k hk).mp h))
      · exact .inl h

theorem AgreesOn.restrict {o ctx root xs ys} (h : AgreesOn o ctx root xs)
    (sub : ∀ x ∈ ys, x ∈ xs) : AgreesOn o ctx root ys :=
  ⟨fun x hx => h.signature x (sub x hx), fun x hx => h.lock x (sub x hx),
   fun x hx => h.keyHash x (sub x hx)⟩

private theorem singleton_iff {o} {env : SatEnv} {root args} (agree : AgreesOn o env.txCtx root args)
    {b : ByteArray} (hb : b ∈ args) :
    thirdPartyCheck o env.txCtx root args [b] = true ↔ ThirdPartyWitness root env.txCtx args [b] :=
  thirdParty_iff (agree.restrict (by simpa using hb))

/-- Check each reusable disclosed opening against the exact supplier lookup. -/
def slotCheck (o : CryptoOracle) (env : SatEnv) (root : CoreFragment) (args : Witness) : Bool :=
  args.all fun b => !(thirdPartyCheck o env.txCtx root args [b]) ||
    root.hashLocks.all fun l => !opens o l b || decide (env.preimageFor l = some b)

theorem slotCheck_iff {o} {env : SatEnv} {root args} (agree : AgreesOn o env.txCtx root args) :
    slotCheck o env root args = true ↔ LocalHashSlotRecovery root env args := by
  simp only [slotCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    LocalHashSlotRecovery]
  constructor
  · intro test b hb eligible l hl hit
    have e := (singleton_iff agree hb).mpr eligible
    have h := (agree.lock b hb l hl).mpr hit
    exact ((test b hb).resolve_left (by simp [e]) l hl).resolve_left (by simp [h])
  · intro slots b hb
    cases h : thirdPartyCheck o env.txCtx root args [b] with
    | false => exact .inl rfl
    | true =>
      right
      intro l hl
      cases hit : opens o l b with
      | false => exact .inl rfl
      | true => exact .inr (slots b hb ((singleton_iff agree hb).mp h) l hl ((agree.lock b hb l hl).mp hit))

/-- Recover a slot by searching only what this spend published. Two distinct
disclosed 32-byte openings of the same lock would make the choice ambiguous. -/
theorem recovery_of_lookup {o} {env : SatEnv} {root args} (agree : AgreesOn o env.txCtx root args)
    (lookup : ∀ l ∈ root.hashLocks, env.preimageFor l = args.find? (opens o l))
    (unique : ∀ l ∈ root.hashLocks, ∀ a ∈ args, ∀ b ∈ args,
      opens o l a = true → opens o l b = true → a = b) : LocalHashSlotRecovery root env args := by
  intro b hb _ l hl opening
  have hit := (agree.lock b hb l hl).mpr opening
  rw [lookup l hl]
  cases found : args.find? (opens o l) with
  | none => exact ((List.find?_eq_none.mp found b hb) hit).elim
  | some a =>
    exact congrArg some (unique l hl a (List.mem_of_find?_eq_some found) b hb
      (List.find?_some found) hit)

private def accepts (o : CryptoOracle) (env : SatEnv) (flags : ScriptFlags) (b : ByteArray)
    (k : PubKey) : Bool :=
  (checkSigEncodingFor flags env.txCtx.sigVersion b k.bytes).isOk && signs o env.txCtx b k

private theorem accepts_iff {o env flags b k} (agree : signs o env.txCtx b k =
    verifySigFor checkSig checkSchnorrSig env.txCtx b k.bytes) :
    accepts o env flags b k = true ↔
      checkSigWithEncoding checkSig checkSchnorrSig flags env.txCtx b k.bytes = .ok true := by
  simp only [accepts, agree, verifySigFor, checkSigWithEncoding]
  cases checkSigEncodingFor flags env.txCtx.sigVersion b k.bytes with
  | error => simp [Except.isOk, Except.toBool]
  | ok u =>
    cases u
    cases checkedVerifySigFor checkSig checkSchnorrSig env.txCtx b k.bytes with
    | error => simp [Except.isOk]
    | ok r =>
      cases r <;> simp [Except.isOk, Except.toBool]
      split <;> split <;> simp

/-- P2WSH needs separation only for an eligible preimage supplied by this
spend and a key of this fragment. Test its encoding and transaction equation. -/
def roleCheck (o : CryptoOracle) (env : SatEnv) (f : ScriptFlags) (root : CoreFragment)
    (args : Witness) : Bool :=
  args.all fun b => !thirdPartyCheck o env.txCtx root args [b] ||
    !(root.hashLocks.any fun l => decide (env.preimageFor l = some b)) ||
    root.keys.all fun k => !accepts o env f b k

theorem roleCheck_iff {o} {env : SatEnv} {root args f} (agree : AgreesOn o env.txCtx root args) :
    roleCheck o env f root args = true ↔ LocalPreimageSignatureDisjoint root env f args := by
  simp only [roleCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.any_eq_true, decide_eq_true_eq, LocalPreimageSignatureDisjoint]
  constructor
  · intro test b hb eligible slot k hk
    have e := (singleton_iff agree hb).mpr eligible
    have no := (test b hb).resolve_left (by simp [e, slot])
    exact mt (accepts_iff (agree.signature b hb k hk)).mpr (no k hk)
  · intro disjoint b hb
    by_cases e : thirdPartyCheck o env.txCtx root args [b] = true
    · by_cases slot : ∃ l ∈ root.hashLocks, env.preimageFor l = some b
      · right
        intro k hk ok
        exact disjoint b hb ((singleton_iff agree hb).mp e) slot k hk
          ((accepts_iff (agree.signature b hb k hk)).mp ok)
      · exact .inl (.inr slot)
    · exact .inl (.inl e)

/-- With DER enforcement, a published hash opening outside the BIP66
grammar cannot also be an accepted ECDSA signature for any fragment key. -/
theorem disjoint_of_nonDER {env : SatEnv} {root args f}
    (version : env.txCtx.sigVersion = .witnessV0) (sound : env.Sound)
    (enforced : (f.derSig || f.lowS || f.strictEncoding) = true)
    (bytes : ∀ b ∈ args, ∀ l ∈ root.hashLocks, env.preimageFor l = some b → ¬DerPolicy.Strict b) :
    LocalPreimageSignatureDisjoint root env f args := by
  rintro b hb _ ⟨l, hl, lookup⟩ k _
  have width := (sound.preimageMatches lookup).1
  have invalid := bytes b hb l hl lookup
  have rejected : checkSignatureEncoding f b = .error .sigDer := by
    rw [DerPolicy.check_eq]
    simp [width, enforced, invalid]
  simp [checkSigWithEncoding, checkSigEncodingFor, version, checkECDSAEncoding, rejected, bind, Except.bind]

end

/-- Fixed-input non-malleability with executable third-party, slot and
signature-role checks. The compiled-run contract supplies agreement with
the satisfaction model for this script's oracle. -/
theorem transaction_unique {sc : ScriptContext} (sane : SaneFragment sc)
    (tx : Transaction) (spent : Array TxOutput) (i : Nat) (env : SatEnv)
    (f : CoreVerificationFlags) (ctx : TxContext) (bytes : ByteArray) (suffix args other : Witness)
    (setup : TxContext.fromTaproot ⟨tx, spent, i, none, .keyPath⟩ .base = .ok ctx)
    (emptySig : tx.inputs[i]!.scriptSig = ByteArray.empty)
    (serialized : CompiledScriptBytes sane.checked.fragment bytes)
    (spend : CompiledScriptSpend sc bytes spent[i]!.scriptPubKey suffix)
    (run : CompiledScriptRun sc env f ctx (transactionSignatureOracle tx i spent[i]!.amount) bytes)
    (generated : satisfyFinal sane.checked.fragment env = some args)
    (checks : let o := transactionSignatureOracle tx i spent[i]!.amount env.txCtx.sigVersion bytes
              thirdPartyCheck o env.txCtx sane.checked.fragment args other = true ∧
              slotCheck o env sane.checked.fragment args = true ∧
              (sc = .p2wsh → roleCheck o env f.script sane.checked.fragment args = true))
    (accepted : verifyTransactionInput f tx spent i (other ++ suffix) = .ok ()) : other = args := by
  have core : CompiledNonMalleability sc := by
    cases sc <;> first | exact p2wshNonMalleability | exact tapscriptNonMalleability
  have ⟨_, _, _, _, _, _, _, version, refines⟩ := run
  rw [← version] at refines
  obtain ⟨third, slots, roles⟩ := checks
  have candidate := (thirdParty_iff (agreesOn_of_refines refines ..)).mp third
  have recover := (slotCheck_iff (agreesOn_of_refines refines ..)).mp slots
  have separate := fun h => (roleCheck_iff (agreesOn_of_refines refines ..)).mp (roles h)
  rw [verifyTransactionInput_eq_core] at accepted
  simp only [setup, emptySig] at accepted
  apply core sane bytes _ suffix env f ctx _ (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr
    ⟨tx, spent, i, none, .keyPath⟩) args other serialized spend run generated
  · cases sc <;> first | exact ⟨candidate, recover, separate rfl⟩ | exact ⟨candidate, recover⟩
  · unfold Except.mapError at accepted
    split at accepted <;> simp_all

end LeanMiniscript.Extraction.WitnessMaterial
