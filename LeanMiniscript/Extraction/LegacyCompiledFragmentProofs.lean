import LeanMiniscript.Extraction.LegacySpendProofs
import LeanMiniscript.Miniscript.SatisfactionPossibilityProofs
import LeanMiniscript.Properties.ResourcePathProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

private theorem permittedMember {xs : List CoreFragment} (ok : listAllowed xs = true) :
    ∀ child ∈ xs, fragmentAllowed child = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp ok
    intro child mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ h) (ih hs child)

theorem candidateArity (f : CoreFragment) (ok : fragmentAllowed f = true) : f.CandidateArity := by
  cases f <;> simp only [CoreFragment.CandidateArity] <;>
    simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at ok
  case and_v x y | and_b x y | or_b x y | or_c x y | or_d x y =>
    exact ⟨candidateArity x ok.1, candidateArity y ok.2⟩
  case andor x y z => exact ⟨candidateArity x ok.1.1, candidateArity y ok.1.2, candidateArity z ok.2⟩
  case a x | s x | c x | v x | j x | n x => exact candidateArity x ok
  case thresh k xs =>
    exact ⟨ok.1.2, fun child mem => candidateArity child (permittedMember ok.2 child mem)⟩
  case multi => exact ok.1.2
  all_goals contradiction
termination_by sizeOf f
decreasing_by
  all_goals simp_all
  all_goals first | omega | (have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _); omega)

/-- Exact existence of a raw satisfaction row for all compiled legacy fragments. -/
theorem satisfaction_possible {t f} (c : Compiled t f) (env : SatEnv) :
    (satisfactionCandidates f env).sat.Possible ↔ f.isSatisfiableWith env.material.atom = true :=
  satisfactionPossible_iff_of_arity c.typed (candidateArity _ c.allowed) env

theorem dissatisfaction_possible {t f} (c : Compiled t f) (d : c.ty.mods.d = true) (env : SatEnv) :
    (satisfactionCandidates f env).dsat.Possible :=
  dissatisfactionPossible_of_arity c.typed (candidateArity _ c.allowed) d env

theorem generated_argument_count {t f env w} (c : Compiled t f) (sat : Bool)
    (generated : (if sat then satisfy f env else dissatisfy f env) = some w) :
    ∃ trace, (if sat then (stackPathBounds f).sat else (stackPathBounds f).dsat) = some trace ∧
      Int.ofNat w.length ≤ trace.netDiff + 1 := by
  have ty : c.ty = ⟨.B, c.ty.mods⟩ := by rw [← c.topLevel]
  exact candidate_length_bound (ty ▸ c.typed) (candidateArity _ c.allowed) sat generated

private def Small (s : Script) := ∀ e ∈ s, e.pushSize ≤ 65

@[simp] private theorem small_nil : Small [] := by simp [Small]
@[simp] private theorem small_cons {e s} : Small (e :: s) ↔ e.pushSize ≤ 65 ∧ Small s := by simp [Small]
@[simp] private theorem small_append {a b} : Small (a ++ b) ↔ Small a ∧ Small b := by simp [Small, or_imp, forall_and]
@[simp] private theorem small_op (op : Opcode) : (ScriptElement.op op).pushSize ≤ 65 := by simp [ScriptElement.pushSize]

private theorem numberBound {n : Nat} (h : n < 2147483648) : (ScriptElement.pushNum n).pushSize ≤ 65 := by
  have bound := decodeScriptNum_scriptNat_of_lt h false
  unfold decodeScriptNum at bound
  split at bound
  · contradiction
  · change ¬ (scriptNat n).size > 4 at ‹¬ _›
    change (scriptNat n).size ≤ 65
    omega

private theorem keyBound {k : PubKey} (valid : KeyEncoding.validatePublicKey k.bytes = true) :
    (ScriptElement.pushData k.bytes).pushSize ≤ 65 := by
  change k.bytes.size ≤ 65
  unfold KeyEncoding.validatePublicKey at valid
  split at valid
  · rename_i h; have w := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1; omega
  · split at valid
    · rename_i h; have w := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1; omega
    · contradiction

private theorem keyPushes {ks s} (h : Bip379KeyPushCompilation ks s)
    (valid : ∀ k ∈ ks, KeyEncoding.validatePublicKey k.bytes = true) : Small s := by
  induction h with
  | nil => simp
  | cons tail ih => exact small_cons.mpr ⟨keyBound (valid _ (.head _)), ih fun k hk => valid k (.tail _ hk)⟩

private theorem verifyBound {script verified} (h : Bip379VerifyCompilation script verified) (s : Small script) :
    Small verified := by cases h <;> simp_all

mutual
private theorem pushBound {f s} (h : Bip379Compilation concreteKeyHash f s) (ok : fragmentAllowed f = true) :
    Small s := by
  cases h <;> simp only [fragmentAllowed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  case zero => simpa using numberBound (n := 0) (by decide)
  case one => simpa using numberBound (n := 1) (by decide)
  case pkK => simpa using keyBound ok
  case pkH k =>
    have size : (concreteKeyHash k).bytes.size = 20 := concreteKeyHash_size k
    simp [ScriptElement.pushSize, size]
  case older n | after n => simpa using numberBound ok.2
  case sha256 h | hash256 h =>
    have size : h.bytes.size = 32 := ok
    simp [ScriptElement.pushSize, size, show (scriptNum 32).size ≤ 65 by decide]
  case ripemd160 h | hash160 h =>
    have size : h.bytes.size = 20 := ok
    simp [ScriptElement.pushSize, size, show (scriptNum 32).size ≤ 65 by decide]
  case andV l r | andB l r | orB l r | orC l r | orD l r => simpa using And.intro (pushBound l ok.1) (pushBound r ok.2)
  case andor x y z =>
    simpa [and_assoc] using And.intro (pushBound x ok.1.1) (And.intro (pushBound z ok.2) (pushBound y ok.1.2))
  case a inner | s inner | c inner | j inner | n inner => simpa using pushBound inner ok
  case v inner v => exact verifyBound v (pushBound inner ok)
  case thresh children => simpa using And.intro (thresholdBound children ok.2) (numberBound ok.1.2)
  case multi k keyList keyScript pats =>
    have len := ok.1.2
    have ub := ok.1.1.2
    have keys := keyPushes pats (List.all_eq_true.mp ok.2)
    simpa [and_assoc] using And.intro (numberBound (by omega : k < 2147483648)) (And.intro keys (numberBound (by omega)))
  all_goals contradiction

private theorem thresholdBound {fs s} (h : Bip379ThreshCompilation concreteKeyHash fs s) (ok : listAllowed fs = true) :
    Small s := by
  cases h with
  | nil => simp
  | cons hd tl => exact small_append.mpr ⟨pushBound hd (Bool.and_eq_true_iff.mp ok).1, tailBound tl (Bool.and_eq_true_iff.mp ok).2⟩

private theorem tailBound {fs s} (h : Bip379ThreshTailCompilation concreteKeyHash fs s) (ok : listAllowed fs = true) :
    Small s := by
  cases h with
  | nil => simp
  | cons hd tl => simpa using And.intro (pushBound hd (Bool.and_eq_true_iff.mp ok).1) (tailBound tl (Bool.and_eq_true_iff.mp ok).2)
end

theorem compiled_push_bound {f} (allowed : fragmentAllowed f = true) :
    ∀ el ∈ compileConcrete f, el.pushSize ≤ 65 := pushBound (compileConcrete_conforms f) allowed

/-- Every checked legacy fragment, including uncompressed-key scripts and
threshold children, has the same first-error BASE execution on its source
instructions and its actual serialized scriptCode. -/
theorem compiled_base_execution {t f} (c : Compiled t f) (flags : CoreVerificationFlags)
    (ctx : TxContext) (o : SignatureVersion → ByteArray → CryptoOracle) (stack : Stack) :
    executeCoreScript flags ctx o {scriptBytes := c.bytes, stack := stack} =
      evaluateScriptCodeRuntime (o .base) c.bytes 0 0 (compileConcrete f) {stack := stack, altStack := [], weight := 0}
        flags.script {ctx with sigVersion := .base, taproot := none} := by
  have size := consensus_script_size c
  apply execute_base_serialized _ _ _ _ _ _ _ c.serialized
  · cases t <;> simp at size <;> omega
  · intro el h
    have bound := compiled_push_bound c.allowed el h
    omega

end LeanMiniscript.Miniscript.Legacy
