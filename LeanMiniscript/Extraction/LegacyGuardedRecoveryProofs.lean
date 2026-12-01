import LeanMiniscript.Extraction.LegacyCompetingExecutionProofs
import LeanMiniscript.Extraction.LegacyVerifyFrameProofs
import LeanMiniscript.Extraction.TapscriptRecovery.KeyExecution
import LeanMiniscript.Extraction.LegacySignatureRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction

/-- Material used to identify an argument after its position has been recovered.
All three clauses concern the original competitor on the fixed transaction. -/
structure CompetingMaterial {t root} (s : Spend t root) (other : Witness) : Prop where
  signature : ∀ b ∈ other, ∀ k ∈ root.keys,
    checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig (s.oracles .base s.compiled.bytes).checkSchnorrSig
      s.flags.script s.context b k.bytes = .ok true → s.env.signatureFor k = some b
  keyHash : ∀ b ∈ other, ∀ k ∈ root.keys, LeanHash160.hash160 b = LeanHash160.hash160 k.bytes → b = k.bytes
  opening : ∀ b ∈ other, ∀ l ∈ root.hashLocks,
    WitnessMaterial.opens (s.oracles .base s.compiled.bytes) l b = true → s.env.preimageFor l = some b
  bound : ∀ b ∈ other, b.size ≤ maxScriptElementSize

theorem CompetingMaterial.of_reuse {t root} {s : Spend t root} (run : Run s) {args other}
    (generated : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (fr : s.Framed other) : CompetingMaterial s other := by
  refine ⟨?_, reuse.keyHash, fun b hb l hl opened => (reuse.opening b hb l hl opened).2, ?_⟩
  · intro b hb k hk checked
    have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes b k.bytes s.context.sigHash).mp
      (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true checked)
    have disclosed := reuse.signature b hb k hk valid
    exact (checked_source_signature run reuse strict hb hk (fun _ h => h) (fun _ h => h)
      (TapscriptWitness.satisfy_material (satisfyFinal_some_satisfy generated) b disclosed)
      (P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok checked) valid).2
  · intro b hb
    apply (fr.1.items b ?_).1
    cases t <;> simp [Target.arguments, hb]

private abbrev evalChild {t root} (s : Spend t root) (code : Script) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) code xs alt s.flags.script s.context

/-- A true B child (or a successful V child when verified) consumes exactly
its generated satisfaction at the head of a competing stack. -/
def Recovers {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) (verified : Bool) : Prop :=
  ∀ {w}, satisfy f s.env = some w → ∀ {xs alt out bs},
    (∀ b ∈ xs, b ∈ other) →
    evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context = .success out bs →
    ∀ rest, (if verified then out = rest else ∃ top, out = top :: rest ∧ castToBool top = true) →
      xs = w.reverse ++ rest ∧ bs = alt

/-- If the two children recover their own frames, and_v recovers the concatenation
in wire order. The verified child establishes provenance for the next input. -/
theorem Recovers.andV {t root other x y v} {s : Spend t root}
    (left : Recovers s other x true) (right : Recovers s other y v) : Recovers s other (.and_v x y) v := by
  intro w gen xs alt out bs seen ok rest final
  obtain ⟨u, z, hu, hz, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
  obtain ⟨mid, aux, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) ok
  obtain ⟨shape, rfl⟩ := left hu seen first mid rfl
  obtain ⟨tail, rfl⟩ := right hz (fun b m => seen b (shape ▸ List.mem_append_right _ m)) second rest final
  exact ⟨by rw [shape, tail]; simp [Witness.combine, List.append_assoc], rfl⟩

private theorem checkSig_input {o : CryptoOracle} {flags ctx} (key : ByteArray) {xs alt out bs top rest}
    (ok : evaluate o [.op .OP_CHECKSIG] (key :: xs) alt flags ctx = .success out bs)
    (shape : out = top :: rest) (truth : castToBool top = true) :
    ∃ sig, xs = sig :: rest ∧ bs = alt ∧ checkSigWithEncoding o.checkSig o.checkSchnorrSig flags ctx sig key = .ok true := by
  subst out
  cases xs with
  | nil => simp [evaluate] at ok
  | cons sig tail =>
    cases check : checkSigWithEncoding o.checkSig o.checkSchnorrSig flags ctx sig key with
    | error => simp [evaluate, check] at ok
    | ok b =>
      cases b <;> simp_all [evaluate]
      grind [show castToBool falseElement = false from rfl, boolToElement]

theorem Recovers.key {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (k : PubKey) (member : k ∈ root.keys) : Recovers s other (.c (.pk_k k)) false := by
  intro w gen xs alt out bs seen ok rest ⟨top, shape, truth⟩
  have step : evalChild s [.op .OP_CHECKSIG] (k.bytes :: xs) alt = .success out bs := by
    simpa [evalChild, compileConcrete, compileWithKeyHash, evaluate] using ok
  obtain ⟨sig, shape, rfl, checked⟩ := checkSig_input _ step shape truth
  have chosen := mat.signature sig (seen sig (shape ▸ .head _)) k member checked
  simp [chosen, List.singleton] at gen
  simpa [← gen] using shape

theorem Recovers.keyHash {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (k : PubKey) (member : k ∈ root.keys) : Recovers s other (.c (.pk_h k)) false := by
  intro w gen xs alt out bs seen ok rest ⟨top, result, truth⟩
  cases xs with
  | nil => simp [compileConcrete, compileWithKeyHash, evaluate] at ok
  | cons key xs =>
    have hash : (concreteKeyHash k).bytes = (s.oracles .base s.compiled.bytes).hash160 key := by
      by_contra bad
      simp [compileConcrete, compileWithKeyHash, evaluate, bad] at ok
    obtain rfl := mat.keyHash key (seen _ (.head _)) k member hash.symm
    have step : evalChild s [.op .OP_CHECKSIG] (k.bytes :: xs) alt = .success out bs := by
      simpa [evalChild, compileConcrete, compileWithKeyHash, evaluate, hash] using ok
    obtain ⟨sig, shape, rfl, checked⟩ := checkSig_input _ step result truth
    have chosen := mat.signature sig (seen sig (.tail _ (shape ▸ .head _))) k member checked
    simp [chosen] at gen
    simp [← gen, shape]

/-- A successful concrete hash lock consumes one 32-byte opening and leaves
both the rest of the main stack and the alternate stack intact. -/
theorem hashLock_opening_input {o : CryptoOracle} {flags ctx} (lock : HashLock) {xs alt top bs rest}
    (bound : ∀ b ∈ xs, b.size ≤ maxScriptElementSize)
    (ok : evaluate o (compileConcrete lock.fragment) xs alt flags ctx = .success (top :: rest) bs)
    (truth : castToBool top = true) :
    ∃ b, xs = b :: rest ∧ bs = alt ∧ WitnessMaterial.opens o lock b = true := by
  cases xs with
  | nil => cases lock <;> simp [HashLock.fragment, compileConcrete, compileWithKeyHash, evaluate] at ok
  | cons b tail =>
    have sizeEq : scriptNum 32 = scriptNat b.size := by
      by_contra bad
      cases lock <;> simp [HashLock.fragment, compileConcrete, compileWithKeyHash, evaluate, bad] at ok
    have decode := decodeScriptNum_scriptNat_of_le_maxScriptElementSize (bound b (.head _)) false
    rw [← sizeEq] at decode
    have width : b.size = 32 := Int.ofNat_inj.mp (Except.ok.inj (decode.symm.trans
      (decodeScriptNum_scriptNat_of_lt (n := 32) (by decide) false)))
    by_cases hash : lock.expected = WitnessMaterial.digest o lock b
    · refine ⟨b, ?_, ?_, decide_eq_true ⟨width, hash.symm⟩⟩ <;>
        cases lock <;> simp_all [HashLock.fragment, HashLock.expected, WitnessMaterial.digest,
          compileConcrete, compileWithKeyHash, evaluate]
    · exfalso
      cases lock <;> simp_all [HashLock.fragment, HashLock.expected, WitnessMaterial.digest,
        compileConcrete, compileWithKeyHash, evaluate] <;> grind [show castToBool falseElement = false from rfl]

theorem Recovers.hashLock {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (lock : HashLock) (member : lock ∈ root.hashLocks) : Recovers s other lock.fragment false := by
  intro w gen xs alt out bs seen ok rest final
  obtain ⟨top, shape, truth⟩ := final
  subst out
  obtain ⟨b, shape, rfl, opened⟩ := hashLock_opening_input lock (fun b m => mat.bound b (seen b m)) ok truth
  have picked := mat.opening b (seen b (shape ▸ .head _)) lock member opened
  cases lock <;> simp [HashLock.fragment, picked, List.singleton] at gen <;> simpa [← gen] using shape

/-- A root B frame with a true singleton output consumes the entire competitor. -/
theorem p2sh_unique_of_competing_recovery {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (recover : ∀ {args other}, satisfyFinal f s.env = some args → Reuse s args other →
      StandardCanonical s other → CompetingMaterial s other → Recovers s other f false) :
    Claim s key .standardCanonicalNonMalleability := by
  intro args other _ fo _ policy gen reuse accepted
  obtain ⟨top, alt, ev, truth⟩ := p2sh_competing_evaluate s key fo (run.p2sh rfl) policy
    run.locktime.1 run.locktime.2 accepted
  have m := CompetingMaterial.of_reuse run gen reuse policy.strictEnc fo
  obtain ⟨shape, _⟩ := recover gen reuse policy m (satisfyFinal_some_satisfy gen)
    (fun _ h => List.mem_reverse.mp h) ev [] ⟨top, rfl, truth⟩
  exact congrArg s.scriptSig (by simpa using congrArg List.reverse shape)

theorem p2sh_unique_of_recovers {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (recover : ∀ other, CompetingMaterial s other → Recovers s other f false) :
    Claim s key .standardCanonicalNonMalleability :=
  p2sh_unique_of_competing_recovery s run key fun _ _ _ m => recover _ m

private theorem verifyAppend (left right : Script) (nonempty : right ≠ []) :
    compileVerify (left ++ right) = left ++ compileVerify right := by
  obtain ⟨pre, last, rfl⟩ := (List.eq_nil_or_concat right).resolve_left nonempty
  simp only [List.concat_eq_append, ← List.append_assoc, compileVerify_append_singleton]
  split <;> simp [List.append_assoc]

private theorem verifyInput {o : CryptoOracle} {flags ctx xs alt out bs}
    (ok : evaluate o [.op .OP_VERIFY] xs alt flags ctx = .success out bs) :
    ∃ top, xs = top :: out ∧ bs = alt ∧ castToBool top = true := by
  cases xs with
  | nil => simp [evaluate] at ok
  | cons x xs =>
    cases h : castToBool x <;> simp_all [evaluate]

/-- Undo terminal VERIFY fusion in a successful concrete evaluation.
The unfused child leaves one truthy item above the verified output. -/
theorem evaluate_verify_input {o : CryptoOracle} {flags ctx} {code : Script}
    (bal : BalancedControlFlow code) {xs alt out bs}
    (ok : evaluate o (compileVerify code) xs alt flags ctx = .success out bs) :
    ∃ top, evaluate o code xs alt flags ctx = .success (top :: out) bs ∧ castToBool top = true := by
  have plain {body : Script} (balanced : BalancedControlFlow body)
      (layout : compileVerify body = body ++ [.op .OP_VERIFY]) {input aux ys zs}
      (run : evaluate o (compileVerify body) input aux flags ctx = .success ys zs) :
      ∃ top, evaluate o body input aux flags ctx = .success (top :: ys) zs ∧ castToBool top = true := by
    rw [layout] at run
    obtain ⟨middle, alt', first, last⟩ := evaluate_append_success balanced run
    obtain ⟨top, rfl, rfl, truth⟩ := verifyInput last
    exact ⟨_, first, truth⟩
  have endIf (pre : Script) : compileVerify (pre ++ [.op .OP_ENDIF]) = (pre ++ [.op .OP_ENDIF]) ++ [.op .OP_VERIFY] := by
    rw [compileVerify_append_singleton]
    simp [verifyReplacement?, List.append_assoc]
  induction bal generalizing xs alt out bs
  case nil => exact plain .nil rfl ok
  case append left right hl hr ihl ihr =>
    by_cases empty : right = []
    · subst right
      simp only [List.append_nil] at ok ⊢
      exact ihl ok
    · rw [verifyAppend left right empty] at ok
      obtain ⟨mid, aux, first, second⟩ := evaluate_append_success hl ok
      obtain ⟨top, result, truth⟩ := ihr second
      exact ⟨top, by rwa [evaluate_balanced_append _ _ _ hl, first], truth⟩
  case ifThen h _ => exact plain (.ifThen h) (endIf _) ok
  case notifThen h _ => exact plain (.notifThen h) (endIf _) ok
  case ifElse h j _ _ => exact plain (.ifElse h j) (endIf _) ok
  case notifElse h j _ _ => exact plain (.notifElse h j) (endIf _) ok
  case atom e normal =>
    cases e <;> try exact plain (.atom normal) rfl ok
    rename_i op
    cases op <;> try exact plain (.atom normal) rfl ok
    case OP_CHECKMULTISIG =>
      cases dec : decodeCheckMultiSigOperandsFor flags ctx xs with
      | error => simp [compileVerify, verifyReplacement?, evaluate, dec] at ok
      | ok ops =>
        cases ck : checkMultiSigFor o.checkSig flags ctx ops.signatures ops.pubkeys with
        | error => simp [compileVerify, verifyReplacement?, evaluate, dec, ck] at ok
        | ok b =>
          cases b <;> cases dummy : checkMultiSigDummy flags ops.dummy <;>
            by_cases null : nullFailSatisfied flags ops.signatures <;>
            simp_all [compileVerify, verifyReplacement?, evaluate]
    all_goals
      cases xs with
      | nil => simp [compileVerify, verifyReplacement?, evaluate] at ok
      | cons x xs =>
        cases xs with
        | nil => simp [compileVerify, verifyReplacement?, evaluate] at ok
        | cons y ys =>
          simp only [compileVerify, List.reverse_cons, List.reverse_nil, List.nil_append,
            verifyReplacement?, evaluate] at ok ⊢
          repeat' split at ok <;> try contradiction
          all_goals simp_all

/-- A truthy concrete run also succeeds after the compiler fuses terminal VERIFY. -/
theorem evaluate_verify_of_truth {o : CryptoOracle} {flags ctx} {code : Script}
    (bal : BalancedControlFlow code) {xs alt top rest bs}
    (ok : evaluate o code xs alt flags ctx = .success (top :: rest) bs)
    (truth : castToBool top = true) :
    evaluate o (compileVerify code) xs alt flags ctx = .success rest bs := by
  have plain {body : Script} (balanced : BalancedControlFlow body)
      (layout : compileVerify body = body ++ [.op .OP_VERIFY]) {input aux}
      (run : evaluate o body input aux flags ctx = .success (top :: rest) bs) :
      evaluate o (compileVerify body) input aux flags ctx = .success rest bs := by
    rw [layout, evaluate_balanced_append _ _ _ balanced, run]
    simp [evaluate, truth]
  have endIf (pre : Script) : compileVerify (pre ++ [.op .OP_ENDIF]) = (pre ++ [.op .OP_ENDIF]) ++ [.op .OP_VERIFY] := by
    rw [compileVerify_append_singleton]
    simp [verifyReplacement?, List.append_assoc]
  induction bal generalizing xs alt
  case nil => exact plain .nil rfl ok
  case atom e normal =>
    cases h : verifyReplacement? e with
    | some b =>
      simpa [compileVerify, h] using evaluate_verify_replacement h ok truth
    | none => exact plain (.atom normal) (by simp [compileVerify, h]) ok
  case append left right hl hr ihl ihr =>
    by_cases empty : right = []
    · subst right
      simp only [List.append_nil] at ok ⊢
      exact ihl ok
    · obtain ⟨mid, aux, first, second⟩ := evaluate_append_success hl ok
      rw [verifyAppend left right empty, evaluate_balanced_append _ _ _ hl, first]
      exact ihr second
  case ifThen h _ => exact plain (.ifThen h) (endIf _) ok
  case notifThen h _ => exact plain (.notifThen h) (endIf _) ok
  case ifElse h j _ _ => exact plain (.ifElse h j) (endIf _) ok
  case notifElse h j _ _ => exact plain (.notifElse h j) (endIf _) ok

theorem Recovers.verify {t root other f} {s : Spend t root} (child : Recovers s other f false) :
    Recovers s other (.v f) true := by
  intro w gen xs alt out bs seen ok rest final
  change out = rest at final
  subst rest
  obtain ⟨top, first, truth⟩ := evaluate_verify_input (compileConcrete_balancedControlFlow f) ok
  exact child gen seen first out ⟨top, rfl, truth⟩

theorem Recovers.normalize {t root other f} {s : Spend t root} (child : Recovers s other f false) :
    Recovers s other (.n f) false := by
  intro w gen xs alt out bs seen ok rest final
  obtain ⟨top, shape, truth⟩ := final
  subst out
  obtain ⟨mid, aux, first, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ok
  cases mid with
  | nil => simp [evaluate] at last
  | cons x tail =>
    cases dec : decodeScriptNum x s.flags.script.minimalData maxArithmeticScriptNumBytes with
    | error => simp [evaluate, dec] at last
    | ok n =>
      by_cases nz : n = 0
      · simp [evaluate, dec, nz] at last
        exact (by grind [show castToBool (boolToElement false) = false from rfl] : False).elim
      · simp [evaluate, dec] at last
        obtain ⟨⟨_, rfl⟩, rfl⟩ := last
        exact child gen seen first _ ⟨_, rfl, TapscriptRecovery.WBoolean.decoded_nonzero_truth dec nz⟩

theorem Recovers.sizeGuard {t root other f} {s : Spend t root} (mat : CompetingMaterial s other)
    (child : Recovers s other f false) : Recovers s other (.j f) false := by
  intro w gen xs alt out bs seen ok rest final
  obtain ⟨top, shape, truth⟩ := final
  subst out
  change evalChild s (.op .OP_SIZE :: .op .OP_0NOTEQUAL :: .op .OP_IF :: (compileConcrete f ++ [.op .OP_ENDIF]))
    xs alt = _ at ok
  cases xs with
  | nil => simp [evalChild, evaluate] at ok
  | cons x xs =>
    have dec := decodeScriptNum_scriptNat_of_le_maxScriptElementSize (mat.bound x (seen x (.head _))) s.flags.script.minimalData
    have splitBody := splitConditional_balanced_ifThen (suffix := []) (compileConcrete_balancedControlFlow f)
    simp only [List.append_nil] at splitBody
    have minimal (b : ByteArray) : minimalIfSatisfied s.flags.script s.context.sigVersion b := trivial
    by_cases empty : x.size = 0
    · obtain rfl := ByteArray.size_eq_zero_iff.mp empty
      rw [empty] at dec
      simp [evalChild, evaluate, dec, minimal] at ok
      split at ok <;> simp_all [ConditionalFrame.select, selectConditionalBranches, evaluate]
      grind [show castToBool ByteArray.empty = false from rfl]
    · have bit : ((x.size : Int) != 0) = true := bne_iff_ne.mpr (by omega)
      have inner : evalChild s (compileConcrete f) (x :: xs) alt = .success (top :: rest) bs := by
        simp [evalChild, evaluate, dec, bit, minimal] at ok
        split at ok <;> simp_all [evalChild, ConditionalFrame.select, selectConditionalBranches]
      exact child gen seen inner _ ⟨_, rfl, truth⟩

theorem Recovers.constant {t root other} (s : Spend t root) (b : Bool) :
    Recovers s other (if b then .one else .zero) false := by
  intro w gen xs alt out bs _ ok rest final
  cases b with
  | false => contradiction
  | true =>
    obtain ⟨top, shape, _⟩ := final
    subst out
    simp at gen
    simp [compileConcrete, compileWithKeyHash, evaluate] at ok
    simp_all

theorem Recovers.timelock {t root other} (s : Spend t root) (relative : Bool) (n : Nat) :
    Recovers s other (if relative then .older n else .after n) false := by
  intro w gen xs alt out bs _ ok rest final
  obtain ⟨top, shape, _⟩ := final
  subst out
  have empty : w = [] := by
    cases relative <;> simp at gen <;> exact gen.2
  subst w
  cases relative <;> simp only [compileConcrete, compileWithKeyHash, evaluate, Bool.false_eq_true, ↓reduceIte] at ok
  all_goals repeat' split at ok <;> try contradiction
  all_goals simp_all

/-- Programs formed by sequencing verified guards with B or V children.
Both key encodings, all four hash locks and the legacy numeric wrappers
may occur at any depth admitted by the compiler. -/
inductive GuardedProgram : CoreFragment → Bool → Prop
  | key (k) : GuardedProgram (.c (.pk_k k)) false
  | keyHash (k) : GuardedProgram (.c (.pk_h k)) false
  | hash (l : HashLock) : GuardedProgram l.fragment false
  | zero : GuardedProgram .zero false
  | one : GuardedProgram .one false
  | after (n) : GuardedProgram (.after n) false
  | older (n) : GuardedProgram (.older n) false
  | verify {x} : GuardedProgram x false → GuardedProgram (.v x) true
  | normalize {x} : GuardedProgram x false → GuardedProgram (.n x) false
  | sizeGuard {x} : GuardedProgram x false → GuardedProgram (.j x) false
  | andV {x y v} : GuardedProgram x true → GuardedProgram y v → GuardedProgram (.and_v x y) v

theorem GuardedProgram.recovers {t root other f v} {s : Spend t root}
    (prog : GuardedProgram f v) (mat : CompetingMaterial s other)
    (keys : ∀ k ∈ f.keys, k ∈ root.keys) (locks : ∀ l ∈ f.hashLocks, l ∈ root.hashLocks) :
    Recovers s other f v := by
  induction prog with
  | key k => exact Recovers.key mat k (keys _ (.head _))
  | keyHash k => exact Recovers.keyHash mat k (keys _ (.head _))
  | hash l => exact Recovers.hashLock mat l (locks _ (by cases l <;> exact .head _))
  | zero => exact Recovers.constant s false
  | one => exact Recovers.constant s true
  | after n => exact Recovers.timelock s false n
  | older n => exact Recovers.timelock s true n
  | verify _ ih => exact Recovers.verify (ih keys locks)
  | normalize _ ih => exact Recovers.normalize (ih keys locks)
  | sizeGuard _ ih => exact Recovers.sizeGuard mat (ih keys locks)
  | andV _ _ ix iy =>
    exact Recovers.andV
      (ix (fun k h => keys k (List.mem_append_left _ h)) (fun l h => locks l (List.mem_append_left _ h)))
      (iy (fun k h => keys k (List.mem_append_right _ h)) (fun l h => locks l (List.mem_append_right _ h)))

/-- Any accepted competitor for this P2SH family has the generated scriptSig,
under the same run, framing, standardness and material contract as the whole profile. -/
theorem guarded_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (prog : GuardedProgram f false) : Claim s key .standardCanonicalNonMalleability :=
  p2sh_unique_of_recovers s run key fun _ mat => prog.recovers mat (fun _ h => h) (fun _ h => h)

end LeanMiniscript.Miniscript.Legacy
