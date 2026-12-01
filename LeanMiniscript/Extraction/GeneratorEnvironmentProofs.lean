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

/-- Proof environment agreeing on the entire fragment. Lookup outside its
finite support supplies no signatures or openings. -/
noncomputable def restrictEnv (root : CoreFragment) (env : SatEnv) (d : HashDefaults) : SatEnv := by
  classical
  exact { env with
    signatureFor := fun k => if k ∈ root.keys then env.signatureFor k else none
    preimageFor := fun l => if l ∈ root.hashLocks then env.preimageFor l else none
    nonPreimageFor := fun l => if l ∈ root.hashLocks then env.nonPreimageFor l else d.other l }

/-- The native compiler may run the original generator and carry the scoped
environment in its proof. Both candidate rows, including their metadata, agree. -/
theorem scoped_candidates (root : CoreFragment) (env : SatEnv) (d : HashDefaults) :
    satisfactionCandidates root (restrictEnv root env d) = satisfactionCandidates root env := by
  apply candidates_congr (restrictEnv root env d) env root rfl
  · intro k mem
    simp [restrictEnv, mem]
  · intro l mem
    simp [restrictEnv, mem]

private theorem isOk_unit (r : Except ScriptError Unit) : r.isOk = true ↔ r = .ok () := by
  cases r with
  | ok u => cases u; decide
  | error _ => constructor <;> intro h <;> contradiction

/-- A passing check with this transaction's oracle supplies both environment
premises of NativeSpend. The only key-universal model premise is empty ECDSA
rejection, which Tapscript discharges by its signature-version rule. -/
theorem scoped_sound {tx : Transaction} {index : Nat} {amount : UInt64} {code : ByteArray}
    {root : CoreFragment} {flags : ScriptFlags} {env : SatEnv}
    (d : HashDefaults) (empty : EmptySignatures env.txCtx)
    (agreement : MaterialAgreement (transactionSignatureOracle tx index amount env.txCtx.sigVersion code) root env)
    (checked : materialOK (transactionSignatureOracle tx index amount env.txCtx.sigVersion code) flags root env = true) :
    (restrictEnv root env d).Sound ∧ (restrictEnv root env d).EncodingSound flags := by
  simp only [materialOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at checked
  obtain ⟨signatures, locks⟩ := checked
  have sigOK {key sig} (selected : (restrictEnv root env d).signatureFor key = some sig) :
      verifySigFor checkSig checkSchnorrSig env.txCtx sig key.bytes = true ∧
      checkSigEncodingFor flags env.txCtx.sigVersion sig key.bytes = .ok () := by
    by_cases mem : key ∈ root.keys
    · have present : env.signatureFor key = some sig := by simpa [restrictEnv, mem] using selected
      have ok := signatures key mem
      simp only [present, Option.all_some, Bool.and_eq_true, isOk_unit] at ok
      exact ⟨(agreement.signature key mem sig present).symm.trans ok.2, ok.1⟩
    · simp [restrictEnv, mem] at selected
  refine ⟨⟨fun _ _ sel => (sigOK sel).1, empty, ?_, ?_⟩, fun _ _ sel => (sigOK sel).2⟩
  · intro l b selected
    by_cases mem : l ∈ root.hashLocks
    · have hit : env.preimageFor l = some b := by simpa [restrictEnv, mem] using selected
      have positive := (locks l mem).1.1
      exact (agreement.opening l mem b (.inl hit)).mp (by simpa [hit] using positive)
    · simp [restrictEnv, mem] at selected
  · intro l
    by_cases mem : l ∈ root.hashLocks
    · simp only [restrictEnv, if_pos mem]
      have h := locks l mem
      refine ⟨h.1.2, fun eq => ?_⟩
      have opened := (agreement.opening l mem _ (.inr rfl)).mpr ⟨h.1.2, eq⟩
      simp [opened] at h
    · simpa [restrictEnv, mem] using d.misses l

/-- Both disclosure checks see the original slots for every lock in the
fragment. The signature check sees the same transaction context. -/
theorem scoped_disclosure (root : CoreFragment) (env : SatEnv) (d : HashDefaults)
    (o : CryptoOracle) (flags : ScriptFlags) (args : Witness) :
    slotCheck o (restrictEnv root env d) root args = slotCheck o env root args ∧
    roleCheck o (restrictEnv root env d) flags root args = roleCheck o env flags root args := by
  classical
  have slots (b : ByteArray) :
      (root.hashLocks.all fun l => !opens o l b || decide ((restrictEnv root env d).preimageFor l = some b)) =
        (root.hashLocks.all fun l => !opens o l b || decide (env.preimageFor l = some b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro h l mem <;> simpa [restrictEnv, mem] using h l mem
  have roles (b : ByteArray) :
      (root.hashLocks.any fun l => decide ((restrictEnv root env d).preimageFor l = some b)) =
        (root.hashLocks.any fun l => decide (env.preimageFor l = some b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨l, mem, h⟩ <;> exact ⟨l, mem, by simpa [restrictEnv, mem] using h⟩
  constructor
  · unfold slotCheck
    simp only [slots]
    rfl
  · unfold roleCheck
    simp only [roles]
    rfl

end LeanMiniscript.Extraction.GeneratorEnvironment
