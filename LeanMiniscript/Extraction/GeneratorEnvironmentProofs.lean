import LeanMiniscript.Extraction.WitnessMaterialProofs
import LeanMiniscript.Script.ReachedOracleProofs

namespace LeanMiniscript.Extraction.GeneratorEnvironment

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Miniscript WitnessMaterial

private theorem childLists (xs : List CoreFragment) : CoreFragment.keysList xs = xs.flatMap CoreFragment.keys ∧
    CoreFragment.hashLocksList xs = xs.flatMap CoreFragment.hashLocks := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [CoreFragment.keysList, CoreFragment.hashLocksList, ih.1, ih.2]

/-- Generator rows depend only on the keys, locks and timelocks of this fragment. -/
theorem candidates_congr (a b : SatEnv) (f : CoreFragment) (tx : a.txCtx = b.txCtx)
    (keys : ∀ k ∈ f.keys, a.signatureFor k = b.signatureFor k)
    (locks : ∀ l ∈ f.hashLocks, a.preimageFor l = b.preimageFor l ∧ a.nonPreimageFor l = b.nonPreimageFor l) :
    satisfactionCandidates f a = satisfactionCandidates f b := by
  cases f with
  | zero | one => rfl
  | pk_k k | pk_h k => simp [satisfactionCandidates, keyCandidates, keys k (by simp [CoreFragment.keys])]
  | after n | older n => simp [satisfactionCandidates, tx]
  | hash256 h | sha256 h | hash160 h | ripemd160 h =>
    obtain ⟨same, other⟩ := locks _ (.head _)
    simp [satisfactionCandidates, hashCandidates, same, other]
  | multi k ks =>
    have same : ks.map (legacyMultiKeyChoice · a) = ks.map (legacyMultiKeyChoice · b) := by
      apply List.map_congr_left
      intro key mem
      simp [legacyMultiKeyChoice, keys key mem]
    simp [satisfactionCandidates, legacyMultiCandidates, same]
  | multi_a k ks =>
    have same : ks.map (multiAKeyChoice · a) = ks.map (multiAKeyChoice · b) := by
      apply List.map_congr_left
      intro key mem
      simp [multiAKeyChoice, keys key mem]
    simp [satisfactionCandidates, multiACandidates, same]
  | a x | s x | c x | d x | v x | j x | n x =>
    simp only [satisfactionCandidates, candidates_congr a b x tx keys locks]
  | and_v x y | and_b x y | or_b x y | or_c x y | or_d x y | or_i x y =>
    have xEq := candidates_congr a b x tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    have yEq := candidates_congr a b y tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    simp only [satisfactionCandidates, xEq, yEq]
  | andor x y z =>
    have xEq := candidates_congr a b x tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    have yEq := candidates_congr a b y tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    have zEq := candidates_congr a b z tx (fun k m => keys k (by simp [CoreFragment.keys, m]))
      (fun l m => locks l (by simp [CoreFragment.hashLocks, m]))
    simp only [satisfactionCandidates, xEq, yEq, zEq]
  | thresh k xs =>
    have same : xs.map (satisfactionCandidates · a) = xs.map (satisfactionCandidates · b) := by
      apply List.map_congr_left
      intro x mem
      apply candidates_congr a b x tx
      · intro j h
        exact keys j (by rw [CoreFragment.keys, (childLists xs).1]; exact List.mem_flatMap.mpr ⟨x,mem,h⟩)
      · intro l h
        exact locks l (by rw [CoreFragment.hashLocks, (childLists xs).2]; exact List.mem_flatMap.mpr ⟨x,mem,h⟩)
    simp only [satisfactionCandidates, satisfactionCandidatesList_eq_map, same]
termination_by sizeOf f
decreasing_by
  all_goals subst_vars
  all_goals try have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  all_goals simp_wf
  all_goals omega

/-- Check the selected signatures, encodings, openings and negative examples
against the supplied oracle on precisely the fragment's keys and locks. -/
def materialOK (o : CryptoOracle) (flags : ScriptFlags) (root : CoreFragment) (env : SatEnv) : Bool :=
  (root.keys.all fun k => (env.signatureFor k).all fun sig =>
    (checkSigEncodingFor flags env.txCtx.sigVersion sig k.bytes).isOk && signs o env.txCtx sig k) &&
  (root.hashLocks.all fun l => (env.preimageFor l).all (opens o l) &&
    (env.nonPreimageFor l).size == 32 && !opens o l (env.nonPreimageFor l))

/-- Interpret only the model queries for the material supplied to this
generator. Wire encodings and preimage sizes are checked by materialOK. -/
structure MaterialAgreement (o : CryptoOracle) (root : CoreFragment) (env : SatEnv) : Prop where
  signature : ∀ k ∈ root.keys, ∀ sig, env.signatureFor k = some sig →
    signs o env.txCtx sig k = verifySigFor checkSig checkSchnorrSig env.txCtx sig k.bytes
  opening : ∀ l ∈ root.hashLocks, ∀ b, (env.preimageFor l = some b ∨ b = env.nonPreimageFor l) →
    (opens o l b = true ↔ l.Matches b)

/-- All bytes consulted by the two generator projections before selection. -/
def generatorItems (root : CoreFragment) (env : SatEnv) : Witness :=
  root.keys.filterMap env.signatureFor ++ root.hashLocks.filterMap env.preimageFor ++
    root.hashLocks.map env.nonPreimageFor

theorem MaterialAgreement.of_agreesOn {o root env}
    (h : AgreesOn o env.txCtx root (generatorItems root env)) : MaterialAgreement o root env := by
  constructor
  · intro k mem sig selected
    apply h.signature sig _ k mem
    simp [generatorItems, List.mem_filterMap, show ∃ j ∈ root.keys, env.signatureFor j = some sig from ⟨k,mem,selected⟩]
  · intro l mem b selected
    apply h.lock b _ l mem
    rcases selected with hit | rfl
    · simp [generatorItems, List.mem_filterMap, show ∃ j ∈ root.hashLocks, env.preimageFor j = some b from ⟨l,mem,hit⟩]
    · simp [generatorItems, List.mem_map, show ∃ j ∈ root.hashLocks, env.nonPreimageFor j = env.nonPreimageFor l from ⟨l,mem,rfl⟩]

/-- SatEnv.Sound asks about empty signatures at every key. Tapscript
rejects them before a cryptographic call, including at unknown key widths. -/
def EmptySignatures (ctx : TxContext) : Prop :=
  ∀ k : PubKey, verifySigFor checkSig checkSchnorrSig ctx falseElement k.bytes = false

theorem emptySignatures_tapscript {ctx : TxContext} (v : ctx.sigVersion = .tapscript) :
    EmptySignatures ctx := by
  intro k
  simp [verifySigFor, checkedVerifySigFor, v, show falseElement = ByteArray.empty from rfl]

/-- Two distinct outputs per hash operation suffice to construct a negative
example for every target absent from this fragment. The two samples and
their widths are data, and distinctness concerns just eight digest calls. -/
structure HashDefaults where
  first : ByteArray
  second : ByteArray
  firstSize : first.size = 32
  secondSize : second.size = 32
  sha : sha256 first ≠ sha256 second
  double : hash256 first ≠ hash256 second
  ripemd : ripemd160 first ≠ ripemd160 second
  hash : hash160 first ≠ hash160 second

/-- The concrete default check inspects two widths and four digest pairs. -/
def defaultsOK (o : CryptoOracle) (a b : ByteArray) : Bool :=
  a.size == 32 && b.size == 32 && decide (o.sha256 a ≠ o.sha256 b) &&
    decide (o.hash256 a ≠ o.hash256 b) && decide (o.ripemd160 a ≠ o.ripemd160 b) &&
    decide (o.hash160 a ≠ o.hash160 b)

def defaultCalls (a b : ByteArray) : List ReachedOracle.Call :=
  [.sha256 a, .sha256 b, .hash256 a, .hash256 b, .ripemd160 a, .ripemd160 b, .hash160 a, .hash160 b]

def HashDefaults.of_samples {o a b} (checked : defaultsOK o a b = true)
    (model : ReachedOracle.Agreement o CryptoOracle.model (defaultCalls a b)) : HashDefaults := by
  simp only [defaultsOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨sa, sb⟩, sha⟩, double⟩, ripemd⟩, hash⟩ := checked
  refine ⟨a, b, sa, sb, ?_, ?_, ?_, ?_⟩
  · exact fun eq => sha ((model (.sha256 a) (by simp [defaultCalls])).trans
        (eq.trans (model (.sha256 b) (by simp [defaultCalls])).symm))
  · exact fun eq => double ((model (.hash256 a) (by simp [defaultCalls])).trans
        (eq.trans (model (.hash256 b) (by simp [defaultCalls])).symm))
  · exact fun eq => ripemd ((model (.ripemd160 a) (by simp [defaultCalls])).trans
        (eq.trans (model (.ripemd160 b) (by simp [defaultCalls])).symm))
  · exact fun eq => hash ((model (.hash160 a) (by simp [defaultCalls])).trans
        (eq.trans (model (.hash160 b) (by simp [defaultCalls])).symm))

private def HashDefaults.other (d : HashDefaults) (l : HashLock) : ByteArray :=
  if l.digest d.first = l.expected then d.second else d.first

private theorem HashDefaults.misses (d : HashDefaults) (l : HashLock) :
    l.Mismatches (d.other l) := by
  have distinct : l.digest d.first ≠ l.digest d.second := by
    cases l <;> first | exact d.sha | exact d.double | exact d.ripemd | exact d.hash
  unfold HashDefaults.other HashLock.Mismatches
  split <;> simp_all [d.firstSize, d.secondSize, ne_comm]

deriving instance DecidableEq for Hash160, Hash256, HashLock

/-- Proof environment agreeing on the entire fragment. Lookup outside its
finite support supplies no signatures or openings. -/
def restrictWith (root : CoreFragment) (env : SatEnv) (outside : HashLock → ByteArray) : SatEnv :=
  { env with
    signatureFor := fun (k : PubKey) => if root.keys.any (fun j => decide (j = k)) then env.signatureFor k else none
    preimageFor := fun (l : HashLock) => if l ∈ root.hashLocks then env.preimageFor l else none
    nonPreimageFor := fun (l : HashLock) => if l ∈ root.hashLocks then env.nonPreimageFor l else outside l }

noncomputable abbrev restrictEnv (root : CoreFragment) (env : SatEnv) (d : HashDefaults) :=
  restrictWith root env d.other

/-- The native compiler may run the original generator and carry the scoped
environment in its proof. Both candidate rows, including their metadata, agree. -/
theorem restrictWith_candidates (root : CoreFragment) (env : SatEnv) (outside : HashLock → ByteArray) :
    satisfactionCandidates root (restrictWith root env outside) = satisfactionCandidates root env := by
  apply candidates_congr (restrictWith root env outside) env root rfl
  · intro k mem
    simp [restrictWith, mem]
  · intro l mem
    simp [restrictWith, mem]

theorem scoped_candidates (root : CoreFragment) (env : SatEnv) (d : HashDefaults) :
    satisfactionCandidates root (restrictEnv root env d) = satisfactionCandidates root env :=
  restrictWith_candidates root env d.other

private theorem isOk_unit (r : Except ScriptError Unit) : r.isOk = true ↔ r = .ok () := by
  cases r with
  | ok u => cases u; decide
  | error _ => constructor <;> intro h <;> contradiction

/-- The transaction and abstract interpretations can each use the same
finite material test. A negative example has both the required width and
a digest different from the lock target. -/
theorem materialOK_iff (o : CryptoOracle) (flags : ScriptFlags) (root : CoreFragment) (env : SatEnv) :
    materialOK o flags root env = true ↔
    (∀ k ∈ root.keys, ∀ sig, env.signatureFor k = some sig →
      checkSigEncodingFor flags env.txCtx.sigVersion sig k.bytes = .ok () ∧ signs o env.txCtx sig k = true) ∧
    (∀ l ∈ root.hashLocks, (∀ b, env.preimageFor l = some b → opens o l b = true) ∧
      (env.nonPreimageFor l).size = 32 ∧ opens o l (env.nonPreimageFor l) = false) := by
  simp [materialOK, List.all_eq_true, Option.all_eq_true, isOk_unit, and_assoc]

/-- Global generator material contracts interpreted by a specific oracle. -/
def SoundFor (o : CryptoOracle) (env : SatEnv) : Prop :=
  (∀ k sig, env.signatureFor k = some sig → signs o env.txCtx sig k = true) ∧
  (∀ k, signs o env.txCtx falseElement k = false) ∧
  (∀ l b, env.preimageFor l = some b → opens o l b = true) ∧
  (∀ l, (env.nonPreimageFor l).size = 32 ∧ opens o l (env.nonPreimageFor l) = false)

theorem restrictWith_sound {o flags root env outside}
    (checked : materialOK o flags root env = true) (empty : ∀ k, signs o env.txCtx falseElement k = false)
    (miss : ∀ l, (outside l).size = 32 ∧ opens o l (outside l) = false) :
    SoundFor o (restrictWith root env outside) ∧ (restrictWith root env outside).EncodingSound flags := by
  obtain ⟨ks, ls⟩ := (materialOK_iff ..).mp checked
  have key {k sig} (got : (restrictWith root env outside).signatureFor k = some sig) :
      checkSigEncodingFor flags env.txCtx.sigVersion sig k.bytes = .ok () ∧ signs o env.txCtx sig k = true := by
    by_cases m : k ∈ root.keys
    · exact ks k m sig (by simpa [restrictWith, m] using got)
    · simp [restrictWith, m] at got
  refine ⟨⟨fun _ _ h => (key h).2, empty, ?_, ?_⟩, fun _ _ h => (key h).1⟩
  · intro l b h
    by_cases m : l ∈ root.hashLocks
    · exact (ls l m).1 b (by simpa [restrictWith, m] using h)
    · simp [restrictWith, m] at h
  · intro l
    by_cases m : l ∈ root.hashLocks
    · simpa [restrictWith, m] using (ls l m).2
    · simpa [restrictWith, m] using miss l

private theorem modelOpen [PrimitiveModel] (l : HashLock) (b : ByteArray) : opens CryptoOracle.model l b = true ↔ l.Matches b := by
  cases l <;> simp [opens, digest, HashLock.Matches, HashLock.digest, CryptoOracle.model]

theorem soundFor_model_iff [PrimitiveModel] (env : SatEnv) : SoundFor CryptoOracle.model env ↔ env.Sound := by
  have miss (l : HashLock) (b : ByteArray) :
      (b.size = 32 ∧ opens CryptoOracle.model l b = false) ↔ l.Mismatches b := by
    rw [← Bool.not_eq_true, modelOpen]
    unfold HashLock.Mismatches HashLock.Matches
    tauto
  simp only [SoundFor, SatEnv.Sound, modelOpen, miss]
  rfl

/-- A passing check with this transaction's oracle supplies both environment
premises of NativeSpend. The only key-universal model premise is empty ECDSA
rejection, which Tapscript discharges by its signature-version rule. -/
theorem scoped_sound {tx : Transaction} {index : Nat} {amount : UInt64} {code : ByteArray}
    {root : CoreFragment} {flags : ScriptFlags} {env : SatEnv}
    (d : HashDefaults) (empty : EmptySignatures env.txCtx)
    (agreement : MaterialAgreement (transactionSignatureOracle tx index amount env.txCtx.sigVersion code) root env)
    (checked : materialOK (transactionSignatureOracle tx index amount env.txCtx.sigVersion code) flags root env = true) :
    (restrictEnv root env d).Sound ∧ (restrictEnv root env d).EncodingSound flags := by
  obtain ⟨ks, ls⟩ := (materialOK_iff ..).mp checked
  have checkedModel : materialOK CryptoOracle.model flags root env = true := by
    apply (materialOK_iff ..).mpr
    constructor
    · intro k m sig h
      exact ⟨(ks k m sig h).1, (agreement.signature k m sig h).symm.trans (ks k m sig h).2⟩
    · intro l m
      obtain ⟨pos, size, neg⟩ := ls l m
      refine ⟨fun b h => (modelOpen l b).mpr ((agreement.opening l m b (.inl h)).mp (pos b h)), size, ?_⟩
      apply Bool.eq_false_iff.mpr
      intro hit
      have h := (agreement.opening l m _ (.inr rfl)).mpr ((modelOpen l _).mp hit)
      simp [neg] at h
  obtain ⟨sound, enc⟩ := restrictWith_sound (outside := d.other) checkedModel empty (by
    intro l
    obtain ⟨size, ne⟩ := d.misses l
    exact ⟨size, Bool.eq_false_iff.mpr (fun h => ne ((modelOpen l _).mp h).2)⟩)
  exact ⟨(soundFor_model_iff _).mp sound, enc⟩

/-- Both disclosure checks see the original slots for every lock in the
fragment. The signature check sees the same transaction context. -/
theorem restrictWith_disclosure (root : CoreFragment) (env : SatEnv) (outside : HashLock → ByteArray)
    (o : CryptoOracle) (flags : ScriptFlags) (args : Witness) :
    slotCheck o (restrictWith root env outside) root args = slotCheck o env root args ∧
    roleCheck o (restrictWith root env outside) flags root args = roleCheck o env flags root args := by
  classical
  have slots (b : ByteArray) :
      (root.hashLocks.all fun l => !opens o l b || decide ((restrictWith root env outside).preimageFor l = some b)) =
        (root.hashLocks.all fun l => !opens o l b || decide (env.preimageFor l = some b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h l mem <;> simpa [restrictWith, mem] using h l mem
  have roles (b : ByteArray) :
      (root.hashLocks.any fun l => decide ((restrictWith root env outside).preimageFor l = some b)) =
        (root.hashLocks.any fun l => decide (env.preimageFor l = some b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨l, mem, h⟩ <;> exact ⟨l, mem, by simpa [restrictWith, mem] using h⟩
  constructor
  · unfold slotCheck
    simp only [slots]
    rfl
  · unfold roleCheck
    simp only [roles]
    rfl

theorem scoped_disclosure (root : CoreFragment) (env : SatEnv) (d : HashDefaults)
    (o : CryptoOracle) (flags : ScriptFlags) (args : Witness) :
    slotCheck o (restrictEnv root env d) root args = slotCheck o env root args ∧
    roleCheck o (restrictEnv root env d) flags root args = roleCheck o env flags root args :=
  restrictWith_disclosure root env d.other o flags args

end LeanMiniscript.Extraction.GeneratorEnvironment
