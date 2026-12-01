import LeanMiniscript.Extraction.LegacyChildMultisigProofs
import LeanMiniscript.Extraction.LegacySwapRecoveryProofs
import LeanMiniscript.Miniscript.CompileAltStackProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction

private theorem atom_alt {o : CryptoOracle} {flags ctx} {e : ScriptElement} {input alt out bs}
    (ordinary : NonConditional e) (noSave : e ≠ .op .OP_TOALTSTACK) (noLoad : e ≠ .op .OP_FROMALTSTACK)
    (ok : evaluate o [e] input alt flags ctx = .success out bs) : bs = alt := by
  cases e
  case' op op => cases op
  all_goals first | contradiction | exact False.elim ordinary | skip
  all_goals rw [evaluate.eq_def] at ok
  all_goals dsimp only at ok
  all_goals repeat' split at ok
  all_goals simp_all [evaluate]

/-- Successfully executing a compiled child preserves its caller's alternate
stack for every concrete oracle, including across nested alternate-stack scopes. -/
theorem evaluate_preserves_alt {o : CryptoOracle} {flags ctx} {code : Script}
    (scope : ScopedAltStack code) {xs alt out bs}
    (ok : evaluate o code xs alt flags ctx = .success out bs) : bs = alt := by
  induction scope generalizing xs alt out bs
  case nil => simp [evaluate] at ok; exact ok.2.symm
  case atom safe => exact atom_alt safe.1 safe.2.1 safe.2.2 ok
  case append bal _ _ ih jh =>
    obtain ⟨_, _, left, right⟩ := evaluate_append_success bal ok
    exact (jh right).trans (ih left)
  case verify bal _ ih =>
    obtain ⟨_, inner, _⟩ := evaluate_verify_input bal ok
    exact ih inner
  case save body bal _ ih =>
    cases xs with
    | nil => simp [evaluate] at ok
    | cons x xs =>
      have inner : evaluate o (body ++ [.op .OP_FROMALTSTACK]) xs (x :: alt) flags ctx = .success out bs := by
        simpa [List.append_assoc, evaluate] using ok
      obtain ⟨_, aux, run, pop⟩ := evaluate_append_success bal inner
      rw [ih run] at pop
      simp [evaluate] at pop
      exact pop.2.symm
  case' single neg x bx _ ih =>
    have route := evaluate_conditional o flags ctx (e := .op (if neg then .OP_NOTIF else .OP_IF))
      (by cases neg <;> rfl) x none bx (by simp) [] xs alt
  case' branch neg x y bx by' _ _ ih jh =>
    have route := evaluate_conditional o flags ctx (e := .op (if neg then .OP_NOTIF else .OP_IF))
      (by cases neg <;> rfl) x (some y) bx (by simpa using by') [] xs alt
  all_goals
    dsimp only at route
    simp only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc] at route ok
    rw [route] at ok
    cases xs with
    | nil => contradiction
    | cons top rest =>
      by_cases min : minimalIfSatisfied flags ctx.sigVersion top
      · cases neg <;> cases bit : castToBool top <;>
          simp [min, ScriptElement.branchChoice, bit] at ok <;>
          first | exact ih ok | exact jh ok | simp [evaluate] at ok; exact ok.2.symm
      · simp [min] at ok

/-- The alternate stack saved by a:X exposes both the parent's operand and
the exact child execution in every accepted competitor. -/
theorem evaluate_alt_child {o : CryptoOracle} {flags ctx f xs alt out bs}
    (ok : evaluate o (compileConcrete (.a f)) xs alt flags ctx = .success out bs) :
    ∃ saved input result, xs = saved :: input ∧ out = saved :: result ∧ bs = alt ∧
      evaluate o (compileConcrete f) input (saved :: alt) flags ctx = .success result (saved :: alt) := by
  cases xs with
  | nil => simp [compileConcrete, compileWithKeyHash, evaluate] at ok
  | cons saved input =>
    have routed : evaluate o (compileConcrete f ++ [.op .OP_FROMALTSTACK]) input (saved :: alt) flags ctx = .success out bs := by
      simpa [compileConcrete, compileWithKeyHash, evaluate, List.append_assoc] using ok
    obtain ⟨result, aux, child, pop⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) routed
    obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack child
    simp [evaluate] at pop
    exact ⟨saved, input, result, rfl, pop.1.symm, pop.2.symm, child⟩

private theorem booland_input {o : CryptoOracle} {flags ctx xs alt bs top rest}
    (ok : evaluate o [.op .OP_BOOLAND] xs alt flags ctx = .success (top :: rest) bs)
    (truth : castToBool top = true) :
    ∃ a b, xs = a :: b :: rest ∧ bs = alt ∧ castToBool a = true ∧ castToBool b = true := by
  cases xs with
  | nil => simp [evaluate] at ok
  | cons a xs =>
    cases xs with
    | nil => simp [evaluate] at ok
    | cons b tail =>
      cases dec : decodeBinaryScriptNums flags a b with
      | error => simp [evaluate, dec] at ok
      | ok p =>
        obtain ⟨x, y⟩ := p
        simp [evaluate, dec] at ok
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ok
        have nz : x ≠ 0 ∧ y ≠ 0 := by simpa using truth
        obtain ⟨dx, dy⟩ := TapscriptWitness.decode_pair_parts dec
        exact ⟨_, _, rfl, rfl, TapscriptRecovery.WBoolean.decoded_nonzero_truth dx nz.1,
          TapscriptRecovery.WBoolean.decoded_nonzero_truth dy nz.2⟩

/-- In a successful and_b(X,a:Y), BOOLAND needs two true operands. The a:
scope preserves X's output while Y consumes its own competing arguments. -/
theorem Recovers.andB_alt {t root other x y} {s : Spend t root}
    (left : Recovers s other x false) (right : Recovers s other y false) :
    Recovers s other (.and_b x (.a y)) false := by
  intro w gen xs alt out bs seen ok rest ⟨top, outEq, truth⟩
  subst out
  obtain ⟨u, v, hu, hv, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
  have bx := compileConcrete_balancedControlFlow x
  have by' := compileConcrete_balancedControlFlow (.a y)
  obtain ⟨both, aux, children, last⟩ := evaluate_append_success (bx.append by') ok
  obtain ⟨mid, la, lx, ry⟩ := evaluate_append_success bx children
  obtain ⟨saved, input, result, rfl, rfl, rfl, child⟩ := evaluate_alt_child ry
  obtain ⟨a, b, shape, rfl, ha, hb⟩ := booland_input last truth
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  obtain ⟨frame, rfl⟩ := left hu seen lx input ⟨_, rfl, ha⟩
  obtain ⟨tail, _⟩ := right hv (fun i h => seen i (frame ▸ List.mem_append_right _ h)) child rest ⟨_, rfl, hb⟩
  exact ⟨by rw [frame, tail]; simp [Witness.combine, List.append_assoc], rfl⟩

/-- A swapped conjunction exposes only the competing argument to Y's
material checks. X's Boolean remains below Y's result. -/
theorem Recovers.andB_swap {t root other x y ty} {s : Spend t root}
    (typed : HasType .p2wsh (.s y) ty) (allowed : fragmentAllowed y = true)
    (left : Recovers s other x false) (right : Recovers s other y false) :
    Recovers s other (.and_b x (.s y)) false := by
  intro w gen xs alt out bs seen ok rest ⟨top, outEq, truth⟩
  subst out
  obtain ⟨u, v, hu, hv, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp gen
  have bx := compileConcrete_balancedControlFlow x
  obtain ⟨mid, aux, children, last⟩ := evaluate_append_success (bx.append (compileConcrete_balancedControlFlow (.s y))) ok
  obtain ⟨input, la, first, second⟩ := evaluate_append_success bx children
  obtain ⟨saved, arg, tail, result, rfl, rfl, rfl, child⟩ := evaluate_swap_child typed allowed second
  obtain ⟨a, b, shape, rfl, ha, hb⟩ := booland_input last truth
  obtain ⟨rfl, tailEq⟩ := List.cons.inj shape
  obtain ⟨rfl, rfl⟩ := List.cons.inj tailEq
  obtain ⟨frame, rfl⟩ := left hu seen first _ ⟨_, rfl, hb⟩
  have member : arg ∈ other := seen _ (frame ▸ List.mem_append_right _ (.head _))
  obtain ⟨row, _⟩ := right hv (by simpa using member) child [] ⟨_, rfl, ha⟩
  simp only [List.append_nil] at row
  rw [frame]
  simp [Witness.combine, List.reverse_append, ← row, List.append_assoc]

/-- Conjunctions may nest on either side. A terminal can mix keys, hashes,
timelocks and guarded chains, or consume a multisignature frame. -/
inductive ConjunctionProgram : CoreFragment → Bool → Prop where
  | guarded {f v} : GuardedProgram f v → ConjunctionProgram f v
  | multi (k keys) : ConjunctionProgram (.multi k keys) false
  | verify {x} : ConjunctionProgram x false → ConjunctionProgram (.v x) true
  | normalize {x} : ConjunctionProgram x false → ConjunctionProgram (.n x) false
  | sizeGuard {x} : ConjunctionProgram x false → ConjunctionProgram (.j x) false
  | andV {x y v} : ConjunctionProgram x true → ConjunctionProgram y v → ConjunctionProgram (.and_v x y) v
  | andB {x y} : ConjunctionProgram x false → ConjunctionProgram y false → ConjunctionProgram (.and_b x (.a y)) false
  | andSwap {x y ty} : HasType .p2wsh (.s y) ty → ConjunctionProgram x false → ConjunctionProgram y false →
      ConjunctionProgram (.and_b x (.s y)) false

open TapscriptWitness in
theorem ConjunctionProgram.recovers {t root args other f v} {s : Spend t root}
    (prog : ConjunctionProgram f v) (run : Run s) (gen : satisfyFinal root s.env = some args)
    (reuse : Reuse s args other) (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true) : Recovers s other f v := by
  induction prog with
  | guarded g => exact g.recovers mat path.keys path.locks
  | multi k keys =>
    simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
    exact Recovers.multisig run gen reuse policy path allowed.1.1.2 allowed.1.2
  | verify _ ih => exact Recovers.verify (ih ((FragmentPath.wrapper .v .here).trans path) allowed)
  | normalize _ ih => exact Recovers.normalize (ih ((FragmentPath.wrapper .n .here).trans path) allowed)
  | sizeGuard _ ih => exact Recovers.sizeGuard mat (ih ((FragmentPath.wrapper .j .here).trans path) allowed)
  | andV _ _ ix iy =>
    exact Recovers.andV (ix ((FragmentPath.left .and_v .here).trans path) (Bool.and_eq_true_iff.mp allowed).1)
      (iy ((FragmentPath.right .and_v .here).trans path) (Bool.and_eq_true_iff.mp allowed).2)
  | andB _ _ ix iy =>
    exact Recovers.andB_alt (ix ((FragmentPath.left .and_b .here).trans path) (Bool.and_eq_true_iff.mp allowed).1)
      (iy ((FragmentPath.right .and_b (.wrapper .a .here)).trans path) (Bool.and_eq_true_iff.mp allowed).2)
  | andSwap typed _ _ ix iy =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact Recovers.andB_swap typed ay (ix ((FragmentPath.left .and_b .here).trans path) ax)
      (iy ((FragmentPath.right .and_b (.wrapper .s .here)).trans path) ay)

/-- Standard canonical scriptSig uniqueness for nested guarded conjunctions,
including multisig leaves with more available signatures than the threshold. -/
theorem conjunction_p2sh_unique {f} (s : Spend .p2sh f) (run : Run s) (key : CoreKeyPathChecker)
    (prog : ConjunctionProgram f false) : Claim s key .standardCanonicalNonMalleability :=
  p2sh_unique_of_competing_recovery s run key fun gen reuse policy mat =>
    prog.recovers run gen reuse policy mat .here s.compiled.allowed

end LeanMiniscript.Miniscript.Legacy
