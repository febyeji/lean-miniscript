import LeanMiniscript.Extraction.LegacyGuardedRecoveryProofs
import LeanMiniscript.Miniscript.TypeSoundnessProofs.BaseFrames

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction

/- A successful run on a fixed number of arguments can be replayed with a
different stack suffix. In particular the caller can remove its own operand
before applying a material-recovery theorem to the isolated argument. -/
private def LocalFrame (code : Script) (inputs outputs : Nat) : Prop :=
  ∀ ⦃o : CryptoOracle⦄ ⦃flags ctx⦄ ⦃args tail alt out bs : Stack⦄, args.length = inputs →
    evaluate o code (args ++ tail) alt flags ctx = .success out bs →
    ∃ result : Stack, result.length = outputs ∧ out = result ++ tail ∧ bs = alt ∧
      ∀ suffix : Stack, evaluate o code (args ++ suffix) alt flags ctx = .success (result ++ suffix) alt

private theorem LocalFrame.seq {left right : Script} {n m r k}
    (bal : BalancedControlFlow left) (first : LocalFrame left n m) (next : LocalFrame right (m + r) k) :
    LocalFrame (left ++ right) (n + r) k := by
  intro o flags ctx args tail alt out bs len ok
  let a := args.take n
  let b := args.drop n
  have al : a.length = n := by simp [a, len]
  have bl : b.length = r := by simp [b, len]
  have split : args = a ++ b := (List.take_append_drop ..).symm
  rw [split, List.append_assoc] at ok
  obtain ⟨mid, aux, l, h⟩ := evaluate_append_success bal ok
  obtain ⟨v, vl, rfl, rfl, replay⟩ := first al l
  rw [← List.append_assoc] at h
  obtain ⟨w, wl, shape, rfl, finish⟩ := next (by simp [vl, bl]) h
  refine ⟨w, wl, shape, rfl, fun suffix => ?_⟩
  rw [split, List.append_assoc, evaluate_balanced_append _ _ _ bal, replay, ← List.append_assoc]
  exact finish suffix

private theorem LocalFrame.zero {code : Script} {k} (h : ∀ (o : CryptoOracle) flags ctx tail alt out bs,
    evaluate o code tail alt flags ctx = .success out bs →
    ∃ v : Stack, v.length = k ∧ out = v ++ tail ∧ bs = alt ∧
      ∀ suffix, evaluate o code suffix alt flags ctx = .success (v ++ suffix) alt) : LocalFrame code 0 k := by
  intro o flags ctx args tail alt out bs len
  obtain rfl := List.eq_nil_of_length_eq_zero len
  exact h o flags ctx tail alt out bs

private theorem LocalFrame.one {code : Script} {k} (h : ∀ (o : CryptoOracle) flags ctx x tail alt out bs,
    evaluate o code (x :: tail) alt flags ctx = .success out bs →
    ∃ v : Stack, v.length = k ∧ out = v ++ tail ∧ bs = alt ∧
      ∀ suffix, evaluate o code (x :: suffix) alt flags ctx = .success (v ++ suffix) alt) : LocalFrame code 1 k := by
  intro o flags ctx args tail alt out bs len
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  exact h o flags ctx x tail alt out bs

private theorem LocalFrame.verify {f n} (child : LocalFrame (compileConcrete f) n 1) :
    LocalFrame (compileConcrete (.v f)) n 0 := by
  intro o flags ctx args tail alt out bs len ok
  have bal := compileConcrete_balancedControlFlow f
  obtain ⟨top, run, truth⟩ := evaluate_verify_input bal ok
  obtain ⟨v, len, shape, rfl, replay⟩ := child len run
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  exact ⟨[], rfl, rfl, rfl, fun suffix => evaluate_verify_of_truth bal (replay suffix) truth⟩

private theorem LocalFrame.checksig : LocalFrame [.op .OP_CHECKSIG] 2 1 := by
  intro o flags ctx args tail alt out bs len ok
  rcases args with _ | ⟨key, _ | ⟨sig, args⟩⟩ <;> simp at len
  subst args
  cases h : checkSigWithEncoding o.checkSig o.checkSchnorrSig flags ctx sig key with
  | error => simp [evaluate, h] at ok
  | ok b =>
    simp [evaluate, h] at ok
    exact ⟨[boolToElement b], rfl, ok.1.symm, ok.2.symm, by simp [evaluate, h]⟩

private theorem LocalFrame.normalize : LocalFrame [.op .OP_0NOTEQUAL] 1 1 := by
  apply LocalFrame.one
  intro o flags ctx x tail alt out bs ok
  cases d : decodeScriptNum x flags.minimalData maxArithmeticScriptNumBytes with
  | error => simp [evaluate, d] at ok
  | ok n =>
    simp [evaluate, d] at ok
    exact ⟨[boolToElement (n != 0)], rfl, ok.1.symm, ok.2.symm, by simp [evaluate, d]⟩

private theorem LocalFrame.compare (k : Nat) : LocalFrame [.pushNum k, .op .OP_EQUAL] 1 1 := by
  apply LocalFrame.one
  intro o flags ctx x tail alt out bs ok
  by_cases eq : scriptNum k = x <;> simp [evaluate, eq] at ok ⊢ <;>
    exact ⟨[_], rfl, ok.1.symm, ok.2.symm, fun _ => rfl⟩

private theorem LocalFrame.hash (l : HashLock) : LocalFrame (compileConcrete l.fragment) 1 1 := by
  apply LocalFrame.one
  intro o flags ctx x tail alt out bs ok
  by_cases size : scriptNum 32 = scriptNat x.size
  · cases l <;> simp [HashLock.fragment, compileConcrete, compileWithKeyHash, evaluate, size] at ok ⊢ <;>
      split at ok <;> cases ok <;> exact ⟨[_], rfl, rfl, rfl, fun _ => by simp [*]⟩
  · cases l <;> simp [HashLock.fragment, compileConcrete, compileWithKeyHash, evaluate, size] at ok

private theorem LocalFrame.timelock (relative : Bool) (n : Nat) :
    LocalFrame (compileConcrete (if relative then .older n else .after n)) 0 1 := by
  apply LocalFrame.zero
  intro o flags ctx tail alt out bs ok
  cases relative <;> simp only [Bool.false_eq_true, ↓reduceIte, compileConcrete, compileWithKeyHash, evaluate] at ok ⊢
  all_goals repeat' split at ok <;> try contradiction
  all_goals exact ⟨[_], rfl, (ExecResult.success.inj ok).1.symm, (ExecResult.success.inj ok).2.symm,
    fun _ => by simp_all⟩

private theorem LocalFrame.andorTail {y z n k} (yes : LocalFrame (compileConcrete y) n k)
    (no : LocalFrame (compileConcrete z) n k) :
    LocalFrame ([.op .OP_NOTIF] ++ compileConcrete z ++ [.op .OP_ELSE] ++ compileConcrete y ++ [.op .OP_ENDIF]) (1+n) k := by
  intro o flags ctx args tail alt out bs len ok
  cases args with
  | nil => simp at len; omega
  | cons top args =>
    have nArgs : args.length = n := by simp at len; omega
    have route (suffix : Stack) := evaluate_conditional o flags ctx (e := .op .OP_NOTIF) rfl
      (compileConcrete z) (some (compileConcrete y)) (compileConcrete_balancedControlFlow z)
      (by simpa using compileConcrete_balancedControlFlow y) [] (top :: (args ++ suffix)) alt
    simp only [List.append_nil] at route
    simp only [List.cons_append, List.nil_append, List.append_assoc] at ok ⊢ route
    rw [route] at ok
    by_cases min : minimalIfSatisfied flags ctx.sigVersion top
    · cases bit : castToBool top <;> simp [min, ScriptElement.branchChoice, bit] at ok
      all_goals
        first | obtain ⟨v, h, shape, rfl, replay⟩ := no nArgs ok
              | obtain ⟨v, h, shape, rfl, replay⟩ := yes nArgs ok
        exact ⟨v, h, shape, rfl, fun suffix => by rw [route]; simpa [min, ScriptElement.branchChoice, bit] using replay suffix⟩
    · simp [min] at ok

private def shortCircuitSuffix (dup : Bool) (f : CoreFragment) : Script :=
  (if dup then [.op .OP_IFDUP] else []) ++ [.op .OP_NOTIF] ++ compileConcrete f ++ [.op .OP_ENDIF]

private theorem LocalFrame.shortTail {f} (dup : Bool) (child : LocalFrame (compileConcrete f) 0 dup.toNat) :
    LocalFrame (shortCircuitSuffix dup f) 1 dup.toNat := by
  apply LocalFrame.one
  intro o flags ctx x tail alt out bs ok
  have splitBody := splitConditional_balanced_ifThen (suffix := []) (compileConcrete_balancedControlFlow f)
  simp only [List.append_nil] at splitBody
  have route (suffix : Stack) : evaluate o (shortCircuitSuffix dup f) (x :: suffix) alt flags ctx =
      (if minimalIfSatisfied flags ctx.sigVersion x then
        if castToBool x then .success ((if dup then [x] else []) ++ suffix) alt
        else evaluate o (compileConcrete f) suffix alt flags ctx
      else .failure (minimalIfError ctx.sigVersion)) := by
    cases dup <;> cases bit : castToBool x <;> by_cases min : minimalIfSatisfied flags ctx.sigVersion x <;>
      simp [shortCircuitSuffix, evaluate, bit, min] <;>
      split <;> simp_all [ConditionalFrame.select, selectConditionalBranches, evaluate]
  rw [route] at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨_, by cases dup <;> rfl, rfl, rfl, fun _ => by rw [route]; simp [*]⟩
    · obtain ⟨v, h, shape, rfl, replay⟩ := child (args := []) rfl ok
      exact ⟨v, h, shape, rfl, fun _ => by rw [route]; simpa [*] using replay _⟩
  · contradiction

private theorem LocalFrame.sizeGuard {f} (child : LocalFrame (compileConcrete f) 1 1) :
    LocalFrame (compileConcrete (.j f)) 1 1 := by
  apply LocalFrame.one
  intro o flags ctx x tail alt out bs ok
  have splitBody := splitConditional_balanced_ifThen (suffix := []) (compileConcrete_balancedControlFlow f)
  simp only [List.append_nil] at splitBody
  cases d : decodeScriptNum (scriptNat x.size) flags.minimalData maxArithmeticScriptNumBytes with
  | error => simp [compileConcrete, compileWithKeyHash, evaluate, d] at ok
  | ok v =>
    let guard := boolToElement (v != 0)
    have route (suffix : Stack) :
        evaluate o (compileConcrete (.j f)) (x :: suffix) alt flags ctx =
          (if minimalIfSatisfied flags ctx.sigVersion guard then
            if castToBool guard then evaluate o (compileConcrete f) (x :: suffix) alt flags ctx
            else .success (x :: suffix) alt
          else .failure (minimalIfError ctx.sigVersion)) := by
      change evaluate o (.op .OP_SIZE :: .op .OP_0NOTEQUAL :: .op .OP_IF :: (compileConcrete f ++ [.op .OP_ENDIF]))
        (x :: suffix) alt flags ctx = _
      by_cases nz : v = 0 <;> by_cases min : minimalIfSatisfied flags ctx.sigVersion guard <;>
        simp_all [evaluate, guard] <;>
        split <;> simp_all [ConditionalFrame.select, selectConditionalBranches, evaluate]
    rw [route] at ok
    split at ok
    · split at ok
      · obtain ⟨v, h, shape, rfl, replay⟩ := child (args := [x]) rfl ok
        exact ⟨v, h, shape, rfl, fun _ => by rw [route]; simpa [*] using replay _⟩
      · cases ok
        exact ⟨[x], rfl, rfl, rfl, fun _ => by rw [route]; simp [*]⟩
    · contradiction

/- K leaves a key on top and defers consumption of its signature to c:. -/
private def consumed (base : BaseType) (one : Bool) : Nat := if base = .K then 0 else one.toNat
private def produced (base : BaseType) : Nat := if base = .V then 0 else 1

private theorem localFrame_of_type {f ty} (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true)
    (one : Bool) (arity : (if one then ty.mods.o else ty.mods.z) = true) :
    LocalFrame (compileConcrete f) (consumed ty.base one) (produced ty.base) := by
  cases typed with
  | zero | one | pk_k =>
    cases one <;> try contradiction
    apply LocalFrame.zero
    intro o flags ctx tail alt out bs ok
    simp [compileConcrete, compileWithKeyHash, evaluate] at ok ⊢
    exact ⟨[_], rfl, ok.1.symm, ok.2.symm, fun _ => rfl⟩
  | after n | older n =>
    cases one <;> first | contradiction | exact LocalFrame.timelock true n | exact LocalFrame.timelock false n
  | sha256 h | hash256 h | ripemd160 h | hash160 h =>
    cases one <;> first | contradiction | exact LocalFrame.hash (.sha256 h) | exact LocalFrame.hash (.hash256 h)
                        | exact LocalFrame.hash (.ripemd160 h) | exact LocalFrame.hash (.hash160 h)
  | pk_h | multi | a_wrap | s_wrap => cases one <;> contradiction
  | multi_a | d_wrap | or_i => contradiction
  | v_wrap tx =>
    exact (localFrame_of_type tx allowed one arity).verify
  | n_wrap tx =>
    exact (localFrame_of_type tx allowed one arity).seq (r := 0) (compileConcrete_balancedControlFlow _) .normalize
  | c_wrap tx =>
    cases one with
    | false => contradiction
    | true => exact (localFrame_of_type tx allowed true arity).seq (r := 1) (compileConcrete_balancedControlFlow _) .checksig
  | j_wrap tx _ =>
    cases one with
    | false => contradiction
    | true => exact (localFrame_of_type tx allowed true arity).sizeGuard
  | @and_v x y mx ty tx ty' _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have compose (i j : Bool) (hi : (if i then mx.o else mx.z) = true)
        (hj : (if j then ty.mods.o else ty.mods.z) = true) :
        LocalFrame (compileConcrete (.and_v x y)) (i.toNat + consumed ty.base j) (produced ty.base) := by
      apply (localFrame_of_type tx ax i hi).seq (r := consumed ty.base j) (compileConcrete_balancedControlFlow _)
      simpa [compileConcrete, produced] using localFrame_of_type ty' ay j hj
    cases one <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at arity
    · simpa [consumed] using compose false false arity.1 arity.2
    · rcases arity with ⟨hz, ho⟩ | ⟨ho, hz⟩
      · simpa using compose false true hz ho
      · have nk : ty.base ≠ .K := fun eq => Bool.noConfusion ((ty'.k_not_z eq).symm.trans hz)
        simpa [consumed, nk] using compose true false ho hz
  | and_b tx tw | or_b tx _ tw _ =>
    obtain ⟨z, o⟩ := tw.w_no_zo rfl
    dsimp only at z o
    cases one <;> simp [z, o] at arity
  | @or_c x y mx my tx _ _ ty | @or_d x y mx my tx _ _ ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have parts : (if one then mx.o else mx.z) = true ∧ my.z = true := by cases one <;> simpa using arity
    have guard := localFrame_of_type tx ax one parts.1
    have arm := localFrame_of_type ty ay false parts.2
    first | have both := guard.seq (r := 0) (compileConcrete_balancedControlFlow x) (LocalFrame.shortTail false arm)
          | have both := guard.seq (r := 0) (compileConcrete_balancedControlFlow x) (LocalFrame.shortTail true arm)
    simpa [compileConcrete, compileWithKeyHash, shortCircuitSuffix, List.append_assoc, consumed, produced] using both
  | @andor x y z mx ty tz tx _ _ hy hz _ eq =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    have compose (i j : Bool) (hi : (if i then mx.o else mx.z) = true)
        (hj : (if j then ty.mods.o else ty.mods.z) = true) (hk : (if j then tz.mods.o else tz.mods.z) = true) :
        LocalFrame (compileConcrete (.andor x y z)) (i.toNat + consumed ty.base j) (produced ty.base) := by
      have yes := localFrame_of_type hy ay j hj
      have no := localFrame_of_type hz az j hk
      rw [← eq] at no
      have both := (localFrame_of_type tx ax i hi).seq (r := consumed ty.base j)
        (compileConcrete_balancedControlFlow x) (LocalFrame.andorTail yes no)
      simpa [compileConcrete, compileWithKeyHash, List.append_assoc, consumed] using both
    cases one <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true] at arity
    · simpa [consumed] using compose false false arity.1.1 arity.1.2 arity.2
    · rcases arity with ⟨⟨a,b⟩,c⟩ | ⟨⟨a,b⟩,c⟩
      · simpa using compose false true a b c
      · have nk : ty.base ≠ .K := fun eq => Bool.noConfusion ((hy.k_not_z eq).symm.trans b)
        simpa [consumed, nk] using compose true false a b c
  | @thresh k x xs mx ts tx _ _ types shape _ _ =>
    cases types with
    | nil =>
      have ar : (if one then mx.o else mx.z) = true := by
        cases one <;> simpa [CorrectnessModifiers.allZ, CorrectnessModifiers.oneOWithRestZ, MiniType.modifiers] using arity
      have ax := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2).1
      have frame := (localFrame_of_type tx ax one ar).seq (r := 0) (compileConcrete_balancedControlFlow _) (LocalFrame.compare k)
      simpa [compileConcrete, compileWithKeyHash, compileThreshWithKeyHash, compileThreshTailWithKeyHash, produced] using frame
    | cons head _ =>
      obtain ⟨noZ, noO⟩ := head.w_no_zo shape.1
      cases one <;> simp [CorrectnessModifiers.allZ, CorrectnessModifiers.oneOWithRestZ, MiniType.modifiers, noZ, noO] at arity
termination_by sizeOf f
decreasing_by all_goals subst_vars; simp_wf <;> omega

/-- SWAP exposes one competing argument to a typed Bo child. Both possible
verdicts preserve the saved operand and the entire suffix. The same child
runs on the isolated argument with its original output and alternate stack. -/
theorem evaluate_swap_child {o : CryptoOracle} {flags ctx f ty xs alt out bs}
    (typed : HasType .p2wsh (.s f) ty) (allowed : fragmentAllowed f = true)
    (ok : evaluate o (compileConcrete (.s f)) xs alt flags ctx = .success out bs) :
    ∃ saved arg tail result, xs = saved :: arg :: tail ∧ out = result :: saved :: tail ∧ bs = alt ∧
      evaluate o (compileConcrete f) [arg] alt flags ctx = .success [result] alt := by
  cases typed with
  | s_wrap tx one =>
    rcases xs with _ | ⟨saved, _ | ⟨arg, tail⟩⟩ <;> try solve | simp [compileConcrete, compileWithKeyHash, evaluate] at ok
    have inner : evaluate o (compileConcrete f) (arg :: saved :: tail) alt flags ctx = .success out bs := by
      simpa [compileConcrete, compileWithKeyHash, evaluate] using ok
    obtain ⟨v, len, shape, rfl, replay⟩ := localFrame_of_type tx allowed true one (args := [arg]) rfl inner
    obtain ⟨result, rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨saved, arg, tail, result, rfl, shape, rfl, replay []⟩

end LeanMiniscript.Miniscript.Legacy
