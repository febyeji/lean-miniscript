import LeanMiniscript.Extraction.LegacySizeGuardProofs
import LeanMiniscript.Extraction.LegacyKeyRowProofs
import LeanMiniscript.Extraction.LegacyNumericBooleanProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- A child's instructions occur in the enclosing script, allowing its last
instruction to have been replaced by v:. -/
private def Within (root code : Script) : Prop :=
  ∀ pre e post, code = pre ++ e :: post →
    (post ≠ [] ∨ verifyReplacement? e = none) → e ∈ root

private theorem Within.child {root code child} (h : Within root code) (pre post : Script)
    (eq : code = pre ++ child ++ post) : Within root child := by
  intro a e b childEq keep
  apply h (pre ++ a) e (b ++ post) (by simp [eq, childEq, List.append_assoc])
  rcases keep with ne | last
  · exact .inl (by simp [ne])
  · exact .inr last

private theorem Within.before {root code child} (h : Within root code) (pre post : Script)
    (eq : code = pre ++ child ++ post) (tail : post ≠ []) : ∀ e ∈ child, e ∈ root := by
  intro e mem
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  exact h (pre ++ a) e (b ++ post) (by simp [eq, List.append_assoc]) (.inl (by simp [tail]))

private theorem Within.ending {root code} (h : Within root code) {pre e}
    (eq : code = pre ++ [e]) (last : verifyReplacement? e = none) : ∀ i ∈ code, i ∈ root := by
  subst code
  intro i mem
  rcases List.mem_append.mp mem with early | late
  · exact h.before [] [e] rfl (by simp) i early
  · simp at late
    subst i
    exact h pre e [] rfl (.inr last)

private theorem Within.unverify {root code} (h : Within root (compileVerify code)) : Within root code := by
  intro pre e post eq keep
  cases post with
  | nil =>
    have last : verifyReplacement? e = none := keep.resolve_left (fun ne => ne rfl)
    rw [eq, compileVerify_append_singleton, last] at h
    exact h pre e [.op .OP_VERIFY] rfl (.inl (by simp))
  | cons next more =>
    obtain ⟨mid, last, tail⟩ : ∃ mid last, next :: more = mid ++ [last] :=
      ⟨_, _, (List.dropLast_concat_getLast (List.cons_ne_nil next more)).symm⟩
    have layout : code = (pre ++ e :: mid) ++ [last] := by rw [eq, tail]; simp
    rw [layout, compileVerify_append_singleton] at h
    cases sub : verifyReplacement? last with
    | none =>
      rw [sub] at h
      exact h pre e (mid ++ [last, .op .OP_VERIFY]) (by simp) (.inl (by simp))
    | some op =>
      rw [sub] at h
      exact h pre e (mid ++ [op]) (by simp) (.inl (by simp))

private def TypedRows {t root} (s : Spend t root) (f : CoreFragment) (ty : MiniType) : Prop :=
  match ty.base with
  | .B => NumericRows s f ty.mods true
  | .K => KeyRows s f true
  | .V => DynamicRows s f false true
  | .W => NumericWRows s f ty.mods true

private theorem DynamicRows.onFramed {t root f r} {s : Spend t root} (rows : DynamicRows s f r) :
    DynamicRows s f r true := fun b w sel => rows b w sel.generated

private theorem NumericRows.onFramed {t root f m} {s : Spend t root} (rows : NumericRows s f m) :
    NumericRows s f m true := fun b w sel => rows b w sel.generated

private theorem KeyRows.onFramed {t root f} {s : Spend t root} (rows : KeyRows s f) :
    KeyRows s f true := fun b w sel => rows b w sel.generated

private theorem withinFull {root code} (members : ∀ e ∈ code, e ∈ root) : Within root code := by
  intro pre e post eq _
  apply members
  simp [eq]

private theorem thresholdType {xs tys x} (h : HasTypeList .p2wsh xs tys) (shape : thresholdRestTypes tys)
    (mem : x ∈ xs) : ∃ m, HasType .p2wsh x ⟨.W,m⟩ ∧ m.u = true := by
  cases h with
  | nil => contradiction
  | @cons first ty xs tys head tail =>
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨base, _, unit, _⟩ := shape
      obtain ⟨b,m⟩ := ty
      change b = .W at base
      subst b
      exact ⟨_, head, unit⟩
    · exact thresholdType tail shape.2.2.2 later
termination_by xs.length

private theorem NumericWRows.retype {framed : Bool} {t root f m n} {s : Spend t root} (h : NumericWRows s f m framed)
    (unit : n.u = true → m.u = true) : NumericWRows s f n framed := by
  intro sat w gen
  obtain ⟨top, value, d, facts, rest⟩ := h sat w gen
  exact ⟨top, value, d, facts.monoUnit unit, rest⟩

/-- Every signature selected at a key in this fragment fits in a Script stack item. -/
def SignatureItemsBounded {t f} (s : Spend t f) : Prop :=
  ∀ k ∈ f.keys, ∀ sig, s.env.signatureFor k = some sig → sig.size ≤ 520

private theorem typed_rows {t root f ty} (s : Spend t root) (run : Run s) (typed : HasType .p2wsh f ty)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    (locks : ∀ l ∈ f.hashLocks, l ∈ root.hashLocks) (member : Within (compileConcrete root) (compileConcrete f)) : TypedRows s f ty := by
  cases typed with
  | zero => exact (DynamicRows.constant s false).onFramed.numeric _
  | one => exact (DynamicRows.constant s true).onFramed.numeric _
  | pk_k k => exact (KeyRows.atom s false k (keys k (.head _)) allowed).onFramed
  | pk_h k => exact (KeyRows.atom s true k (keys k (.head _)) allowed).onFramed
  | older n => exact (NumericRows.timelock s run true n allowed).onFramed
  | after n => exact (NumericRows.timelock s run false n allowed).onFramed
  | sha256 h => exact (DynamicRows.hashLock s run (.sha256 h) allowed (locks _ (.head _)) false).onFramed.numeric _
  | hash256 h => exact (DynamicRows.hashLock s run (.hash256 h) allowed (locks _ (.head _)) false).onFramed.numeric _
  | hash160 h => exact (DynamicRows.hashLock s run (.hash160 h) allowed (locks _ (.head _)) false).onFramed.numeric _
  | ripemd160 h => exact (DynamicRows.hashLock s run (.ripemd160 h) allowed (locks _ (.head _)) false).onFramed.numeric _
  | multi k ks _ _ => exact (DynamicRows.multi s run allowed keys false).onFramed.numeric _
  | or_i | d_wrap | multi_a => contradiction
  | @j_wrap x m tx nonzero =>
    have full := member.before [.op .OP_SIZE,.op .OP_0NOTEQUAL,.op .OP_IF] [.op .OP_ENDIF] rfl (by simp)
    have child : NumericRows s x m true := typed_rows s run tx allowed keys locks (withinFull full)
    apply child.sizeGuard (n := {o := m.o, n := true, d := true, u := m.u}) id full
    intro w gen
    obtain ⟨top, rest, eq, ne, _⟩ := generated_nonempty_top s run tx allowed keys locks nonzero gen.generated
    exact ⟨top, rest, eq, ne, (gen.2.runtimeTop eq)⟩
  | @c_wrap x m typed =>
    have scope := member.child [] [.op .OP_CHECKSIG] rfl
    have child : KeyRows s x true := typed_rows s run typed allowed keys locks scope
    exact (child.check run).numeric _
  | @n_wrap x m typed =>
    have scope := member.child [] [.op .OP_0NOTEQUAL] rfl
    have child : NumericRows s x m true := typed_rows s run typed allowed keys locks scope
    exact child.normalize.numeric _
  | @v_wrap x m typed =>
    have child : NumericRows s x m true := typed_rows s run typed allowed keys locks member.unverify
    exact child.verify
  | @a_wrap x m typed =>
    have scope := member.child [.op .OP_TOALTSTACK] [.op .OP_FROMALTSTACK] rfl
    have child : NumericRows s x m true := typed_rows s run typed allowed keys locks scope
    exact (NumericWRows.alt child).retype id
  | @s_wrap x m typed one =>
    have scope := member.child (child := compileConcrete x) [.op .OP_SWAP] [] (by simp [compileConcrete, compileWithKeyHash])
    have child : NumericRows s x m true := typed_rows s run typed allowed keys locks scope
    exact (NumericWRows.swap child (fun sat _ gen => (generated_arity typed allowed s.env sat gen).2 one)).retype id
  | @and_v x y mx ty tx tt branch =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have hx : DynamicRows s x false true := typed_rows s run tx ax (fun k h => keys _ (List.mem_append_left _ h))
      (fun l h => locks _ (List.mem_append_left _ h)) (member.child [] (compileConcrete y) rfl)
    have hy := typed_rows s run tt ay (fun k h => keys _ (List.mem_append_right _ h))
      (fun l h => locks _ (List.mem_append_right _ h))
      (member.child (compileConcrete x) [] (by simp [compileConcrete, compileWithKeyHash]))
    obtain ⟨b,my⟩ := ty
    cases b with
    | B => exact NumericRows.andV hx hy id
    | V => exact DynamicRows.andV hx hy
    | K => exact KeyRows.andV hx hy
    | W => contradiction
  | @and_b x y mx my tx ty | @or_b x y mx my tx _ ty _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have hx : NumericRows s x mx true := typed_rows s run tx ax (fun k h => keys _ (List.mem_append_left _ h))
      (fun l h => locks _ (List.mem_append_left _ h)) (member.child [] (compileConcrete y ++ [_]) (by
        simp [compileConcrete, compileWithKeyHash, List.append_assoc]; rfl))
    have hy : NumericWRows s y my true := typed_rows s run ty ay (fun k h => keys _ (List.mem_append_right _ h))
      (fun l h => locks _ (List.mem_append_right _ h)) (member.child (compileConcrete x) [_] rfl)
    first | exact (NumericRows.boolean false hx hy).numeric _ | exact (NumericRows.boolean true hx hy).numeric _
  | @or_c x y mx my tx _ ux ty | @or_d x y mx my tx _ ux ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have full : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root := by
      apply member.before (compileConcrete x ++ _) [.op .OP_ENDIF] rfl (by simp)
    have hx : NumericRows s x mx true := typed_rows s run tx ax (fun k h => keys _ (List.mem_append_left _ h))
      (fun l h => locks _ (List.mem_append_left _ h)) (member.child [] _ (by
        simp [compileConcrete, compileWithKeyHash, List.append_assoc]; rfl))
    have hy := typed_rows s run ty ay (fun k h => keys _ (List.mem_append_right _ h))
      (fun l h => locks _ (List.mem_append_right _ h)) (withinFull full)
    first | exact DynamicRows.shortCircuit false full (hx.unit ux) hy | exact NumericRows.orD full (hx.unit ux) hy id
  | @andor x y z mx ty tz tx _ ux tty ttz branch same =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    have full := member.ending (pre := _) (e := .op .OP_ENDIF) rfl rfl
    have hx : NumericRows s x mx true := typed_rows s run tx ax (fun k h => keys k (by simp [CoreFragment.keys,h]))
      (fun l h => locks l (by simp [CoreFragment.hashLocks,h])) (withinFull (fun e h => full e (by
        simp only [compileConcrete] at h; simp [compileConcrete, compileWithKeyHash, h])))
    have hy := typed_rows s run tty ay (fun k h => keys k (by simp [CoreFragment.keys,h]))
      (fun l h => locks l (by simp [CoreFragment.hashLocks,h])) (withinFull (fun e h => full e (by
        simp only [compileConcrete] at h; simp [compileConcrete, compileWithKeyHash, h])))
    have hz := typed_rows s run ttz az (fun k h => keys k (by simp [CoreFragment.keys,h]))
      (fun l h => locks l (by simp [CoreFragment.hashLocks,h])) (withinFull (fun e h => full e (by
        simp only [compileConcrete] at h; simp [compileConcrete, compileWithKeyHash, h])))
    obtain ⟨b,my⟩ := ty
    obtain ⟨c,mz⟩ := tz
    change b = c at same
    subst c
    cases b with
    | B =>
      apply NumericRows.andor full (hx.unit ux) hy hz
      · exact fun h => (Bool.and_eq_true_iff.mp h).1
      · exact fun h => (Bool.and_eq_true_iff.mp h).2
    | V => exact DynamicRows.andor full (hx.unit ux) hy hz
    | K => exact KeyRows.andor full (hx.unit ux) hy hz
    | W => contradiction
  | @thresh k x xs mx ts tx _ ux typedTail shape _ _ =>
    obtain ⟨ax, axs⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2
    have full := member.before [] [.pushNum k, .op .OP_EQUAL] rfl (by simp)
    have children (y) (m : y ∈ x :: xs) : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root := by
      intro e h
      apply full
      exact thresholdChildPrefix m e h
    have head : NumericRows s x mx true := typed_rows s run tx ax (fun k h => keys _ (List.mem_append_left _ h))
      (fun l h => locks _ (List.mem_append_left _ h)) (withinFull (children x (.head _)))
    apply DynamicRows.numeric (DynamicRows.threshold allowed (head.unit ux) ?_)
    intro y mem
    obtain ⟨m, child, unit⟩ := thresholdType typedTail shape mem
    have row : NumericWRows s y m true := typed_rows s run child (permittedMember axs y mem)
      (fun k h => keys _ (TapscriptWitness.threshold_keys_member (List.mem_cons_of_mem x mem) k h))
      (fun l h => locks _ (TapscriptWitness.threshold_locks_member (List.mem_cons_of_mem x mem) l h))
      (withinFull (children y (.tail _ mem)))
    exact row.unit unit
termination_by sizeOf f
decreasing_by
  all_goals subst_vars
  all_goals try have small := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
  all_goals simp_wf
  all_goals omega

/-- Generated satisfaction, dissatisfaction and resource bounds for every
checked fragment, using the item sizes of the actual scriptSig. -/
theorem typed_claims {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits := by
  have rows := typed_rows s run s.compiled.typed s.compiled.allowed (fun _ h => h) (fun _ h => h)
    (withinFull (fun _ h => h))
  unfold TypedRows at rows
  rw [s.compiled.topLevel] at rows
  have verdict := NumericRows.verdict s run key rows
  refine ⟨fun _ fr gen => verdict true fr (satisfyFinal_some_satisfy gen), fun _ fr gen => verdict false fr gen, ?_⟩
  intro w fr generated e failed
  rcases generated with sat | dsat
  · rw [verdict true fr sat] at failed
    contradiction
  · rw [verdict false fr dsat] at failed
    cases failed
    rfl

/-- Both legacy targets have generated verdicts and resource limits for
every checked script without OP_IF. This still admits andor, or_c and
or_d, which compile to NOTIF. In the legacy profile j: emits OP_IF. -/
theorem typed_claims_without_if {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (noIf : .op .OP_IF ∉ compileConcrete f) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits :=
  Function.const _ (typed_claims s run key) noIf

/-- All typed constructors, including nested j:, execute both generated
rows when the environment's selected signatures fit in stack elements. -/
theorem typed_claims_of_bounded_signatures {t f} (s : Spend t f) (run : Run s) (key : CoreKeyPathChecker)
    (bounded : SignatureItemsBounded s) :
    Claim s key .satisfaction ∧ Claim s key .dissatisfaction ∧ Claim s key .resourceLimits :=
  Function.const _ (typed_claims s run key) bounded

/-- DERSIG, LOW_S or STRICTENC bounds every provided BASE signature. -/
theorem signatureItemsBounded_of_der {t f} {s : Spend t f} (run : Run s)
    (der : (s.flags.script.derSig || s.flags.script.lowS || s.flags.script.strictEncoding) = true) :
    SignatureItemsBounded s := by
  intro k mem sig hit
  obtain ⟨valid, enc⟩ := run.signature k mem sig hit
  by_contra tooLarge
  have bad : ¬ DerPolicy.Strict sig := fun h => tooLarge (Nat.le_trans h.2.1 (by decide))
  have ne := valid.1
  simp [checkSigEncodingFor, checkECDSAEncoding, DerPolicy.check_eq, der, bad, ne, bind, Except.bind] at enc

theorem bareSatisfaction : Obligation .whole .bare .satisfaction :=
  fun _ _ s run key => (typed_claims s run key).1

theorem bareDissatisfaction : Obligation .whole .bare .dissatisfaction :=
  fun _ _ s run key => (typed_claims s run key).2.1

theorem bareResourceLimits : Obligation .whole .bare .resourceLimits :=
  fun _ _ s run key => (typed_claims s run key).2.2

theorem p2shSatisfaction : Obligation .whole .p2sh .satisfaction :=
  fun _ _ s run key => (typed_claims s run key).1

theorem p2shDissatisfaction : Obligation .whole .p2sh .dissatisfaction :=
  fun _ _ s run key => (typed_claims s run key).2.1

theorem p2shResourceLimits : Obligation .whole .p2sh .resourceLimits :=
  fun _ _ s run key => (typed_claims s run key).2.2

end LeanMiniscript.Miniscript.Legacy
