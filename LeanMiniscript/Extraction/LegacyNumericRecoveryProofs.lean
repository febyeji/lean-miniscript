import LeanMiniscript.Extraction.LegacyBooleanChoiceRecoveryProofs
import LeanMiniscript.Miniscript.MalleabilityInferenceProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness
open TapscriptRecovery.OrI

/-- Inverting 0NOTEQUAL classifies the child by its decoded number. -/
theorem ClassifiesB.normalize {t root f other} {s : Spend t root} (child : ClassifiesB s other f) :
    ClassifiesB s other (.n f) := by
  intro w rest alt value seen ok
  obtain ⟨mid, aux, inner, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ok
  obtain rfl := evaluate_preserves_alt (compileWithKeyHash_conforms concreteKeyHash f).scopedAltStack inner
  cases mid with
  | nil => simp [evaluate] at last
  | cons v tail =>
    cases dec : decodeScriptNum v s.flags.script.minimalData maxArithmeticScriptNumBytes with
    | error e => simp [evaluate, dec] at last
    | ok n =>
      simp only [evaluate, dec, ExecResult.success.injEq, List.cons.injEq] at last
      obtain ⟨⟨rfl,rfl⟩, _⟩ := last
      rw [castToBool_boolToElement, ← decoded_truth dec]
      have row := child seen inner
      refine ⟨row.hit, fun gen exc => row.agrees gen fun off => ?_⟩
      obtain ⟨⟨m, hm, e⟩, no⟩ := exc off
      cases hm with | n hx => exact ⟨⟨_, hx, e⟩, no⟩

/-- A successful legacy timelock returns its literal and leaves every
argument on the stack. Its generated satisfaction is the empty unsigned row. -/
theorem competing_timelock {t root xs alt out bs} {s : Spend t root} (run : Run s) (relative : Bool) (n : Nat)
    (allowed : fragmentAllowed (lockFragment relative n) = true)
    (ok : evaluate (s.oracles .base s.compiled.bytes) (compileConcrete (lockFragment relative n))
      xs alt s.flags.script s.context = .success out bs) :
    out = scriptNum n :: xs ∧ bs = alt ∧ castToBool (scriptNum n) = true ∧
      (satisfactionCandidates (lockFragment relative n) s.env).sat = .usable [] false := by
  have valid : validTimelockArg n := by cases relative <;> simpa [lockFragment, fragmentAllowed, validTimelockArg] using allowed
  have facts := TimelockExecutionFacts.of_validTimelockArg (flags := s.flags.script) valid
  have dec : decodeScriptNum (scriptNum n) s.flags.script.minimalData maxTimelockScriptNumBytes = .ok n := facts.decoded
  have positive : castToBool (scriptNum n) = true := facts.positive
  have nn : ¬(n : Int) < 0 := by omega
  cases relative <;> simp only [lockFragment, compileConcrete, compileWithKeyHash, evaluate,
    Bool.false_eq_true, ↓reduceIte, dec, nn] at ok
  all_goals split at ok <;> try contradiction
  all_goals simp_all [lockFragment, run.transaction]

theorem ClassifiesB.timelock {t root other} {s : Spend t root} (run : Run s) (relative : Bool) (n : Nat)
    (allowed : fragmentAllowed (lockFragment relative n) = true) : ClassifiesB s other (lockFragment relative n) := by
  intro w rest alt value _ ok
  obtain ⟨shape, _, truth, sat⟩ := competing_timelock run relative n allowed ok
  obtain ⟨rfl, tail⟩ := List.cons.inj shape
  have empty : w = [] := by simpa [Witness.toInitialStack] using congrArg List.length tail
  subst w
  rw [truth]
  exact ⟨by simp [CandidatePair.unsignedSat, sat, CandidateResult.usable],
    fun gen _ => by simpa [generatedRow, satisfy, sat, CandidateResult.usable, CandidateResult.usableWitness?] using gen⟩

/-- For a false hash comparison the lock lacks the expressive modifier.
On success the material contract fixes the actual 32-byte opening. -/
theorem ClassifiesB.hash {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (l : HashLock) (member : l ∈ root.hashLocks) : ClassifiesB s other l.fragment := by
  intro w rest alt value seen ok
  cases truth : castToBool value with
  | false =>
    refine ⟨by simp, fun _ excluded => ?_⟩
    obtain ⟨_, hm, e⟩ := (excluded rfl).1
    cases l <;> cases hm <;> contradiction
  | true =>
    obtain ⟨b, input, _, opens⟩ := hashLock_opening_input l (fun b h => mat.bound b (seen b h)) ok truth
    have selected := mat.opening b (seen b (input ▸ .head _)) l member opens
    have wire : w = [b] := by
      have same : w.toInitialStack = [b] := List.append_cancel_right input
      simpa [Witness.toInitialStack] using congrArg List.reverse same
    subst w
    constructor
    · cases l <;> simp [HashLock.fragment, hashCandidates, selected, CandidatePair.unsignedSat, CandidateResult.usable]
    · intro expected gen _
      cases l <;> simpa [generatedRow, HashLock.fragment, hashCandidates, selected, List.singleton] using gen

abbrev booleanFragment (disj : Bool) (x y : CoreFragment) :=
  if disj then CoreFragment.or_b x y else .and_b x y

/-- Split the B/W arguments at the actual stack suffixes. Both children
run before the numeric opcode, which may see either W output order. -/
private theorem classifyBinary {t root x y other mx my} {s : Spend t root} (disj : Bool)
    (tx : HasType .p2wsh x ⟨.B, mx⟩) (ty : HasType .p2wsh y ⟨.W, my⟩)
    (ax : fragmentAllowed x = true) (ay : fragmentAllowed y = true)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (left : ClassifiesB s other x) (right : ClassifiesW s other y)
    (combine : ∀ {a b u v}, RowAgreement s other x a u → RowAgreement s other y b v →
      RowAgreement s other (booleanFragment disj x y) (if disj then a || b else a && b) (Witness.combine u v)) :
    ClassifiesB s other (booleanFragment disj x y) := by
  intro w rest alt value seen ok
  have code : compileConcrete (booleanFragment disj x y) = (compileConcrete x ++ compileConcrete y) ++
      [.op (if disj then .OP_BOOLOR else .OP_BOOLAND)] := by cases disj <;> rfl
  change evaluate _ (compileConcrete (booleanFragment disj x y)) _ _ _ _ = _ at ok
  rw [code] at ok
  obtain ⟨_, _, both, last⟩ := evaluate_append_success
    ((compileConcrete_balancedControlFlow x).append (compileConcrete_balancedControlFlow y)) ok
  obtain ⟨_, _, first, second⟩ := evaluate_append_success (compileConcrete_balancedControlFlow x) both
  obtain ⟨u, tail, a, input, rfl, rfl⟩ := evaluate_b_frame tx ax policy.nullDummy policy.nullFail
    (fun b h => mat.bound b (seen b h)) first
  have next b (h : b ∈ tail) := seen b (input ▸ List.mem_append_right _ h)
  obtain ⟨v, suffix, b, order, frame, rfl, rfl⟩ := evaluate_w_frame ty ay policy.nullDummy policy.nullFail
    (fun b h => mat.bound b (next b h)) second
  obtain ⟨result, _⟩ := evaluate_boolean_operands disj order a b last
  obtain ⟨rfl,rfl⟩ := List.cons.inj result
  simp only [castToBool_boolToElement]
  have wire : w = Witness.combine u v := by
    rw [frame, ← List.append_assoc] at input
    simpa [Witness.toInitialStack, Witness.combine] using congrArg List.reverse (List.append_cancel_right input)
  rw [wire]
  rw [input] at seen first
  rw [frame] at next second
  exact combine (left seen first) (right order next second)

theorem ClassifiesB.orB {t root x y other args ty m} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other) (path : FragmentPath (.or_b x y) root)
    (typed : HasType .p2wsh (.or_b x y) ty) (mal : HasMalleability .p2wsh (.or_b x y) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.or_b x y) = true)
    (left : ClassifiesB s other x) (right : ClassifiesW s other y) : ClassifiesB s other (.or_b x y) := by
  have parent := typed
  cases typed with
  | or_b tx _ ty _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact classifyBinary true tx ty ax ay policy mat left right
      (fun rx ry => RowAgreement.orB run gen reuse policy path parent mal nm allowed rx ry)

/-- Without a signature for either child, an expressive false conjunction
has two false operands. The two overcomplete candidates require a signature. -/
theorem RowAgreement.andB {t root x y other a b u v mx my m} {s : Spend t root}
    (tx : HasType .p2wsh x ⟨.B, mx⟩) (ty : HasType .p2wsh y ⟨.W, my⟩)
    (ax : fragmentAllowed x = true) (ay : fragmentAllowed y = true)
    (mal : HasMalleability .p2wsh (.and_b x y) m) (nm : m.nonMalleable = true)
    (rx : RowAgreement s other x a u) (ry : RowAgreement s other y b v) :
    RowAgreement s other (.and_b x y) (a && b) (Witness.combine u v) := by
  constructor
  · intro on signed
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp on
    by_contra no
    have raw := unsigned_combine (rx.unsigned rfl (fun h => no (CheckedSlot.of_child (.left .and_b .here) h)))
      (ry.unsigned rfl (fun h => no (CheckedSlot.of_child (.right .and_b .here) h)))
    have yes : (satisfactionCandidates (.and_b x y) s.env).unsignedSat = true := unsignedSat_iff_rawUnsigned.mpr raw
    rw [yes] at signed
    contradiction
  · intro expected sel exc
    cases on : a && b with
    | true =>
      obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp on
      obtain ⟨i, j, si, sj, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp sel
      exact congrArg₂ Witness.combine (rx.agrees si (by simp)) (ry.agrees sj (by simp))
    | false =>
      obtain ⟨⟨_, hm, e⟩, no⟩ := exc on
      obtain rfl := mal.unique hm
      cases hm with
      | and_b hx hy =>
        simp only [Bool.and_eq_true] at nm e
        have lx := candidateModifiers_of_arity s.env (candidateArity x ax) tx hx
        have ly := candidateModifiers_of_arity s.env (candidateArity y ay) ty hy
        have sx := lx.signedSat e.1.2
        have sy := ly.signedSat e.2
        have noX := fun h => no (CheckedSlot.of_child (.left .and_b .here) h)
        have noY := fun h => no (CheckedSlot.of_child (.right .and_b .here) h)
        have offX : a = false := by
          cases a
          · rfl
          · exact (signed_excludes_unsigned sx (rx.unsigned rfl noX)).elim
        have offY : b = false := by
          cases b
          · rfl
          · exact (signed_excludes_unsigned sy (ry.unsigned rfl noY)).elim
        subst a; subst b
        obtain ⟨cx, dx, ux, _⟩ := lx.expressiveDsat nm.1 e.1.1.1
        obtain ⟨cy, dy, uy, _⟩ := ly.expressiveDsat nm.2 e.1.1.2
        have both := unsigned_combine (show RawUnsigned _ from ⟨cx, dx, ux⟩) (show RawUnsigned _ from ⟨cy, dy, uy⟩)
        change ((((_ : CandidateResult).select _).select _).usableWitness?) = some expected at sel
        have canonical := unsigned_select_left both (unsigned_select_left (unsigned_select_left_raw both) sel)
        obtain ⟨i, j, di, dj, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp canonical
        exact congrArg₂ Witness.combine (rx.agrees di (fun _ => ⟨⟨_, hx, e.1.1.1⟩, noX⟩))
          (ry.agrees dj (fun _ => ⟨⟨_, hy, e.1.1.2⟩, noY⟩))

theorem ClassifiesB.andB {t root x y other ty m} {s : Spend t root}
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (typed : HasType .p2wsh (.and_b x y) ty) (mal : HasMalleability .p2wsh (.and_b x y) m)
    (nm : m.nonMalleable = true) (allowed : fragmentAllowed (.and_b x y) = true)
    (left : ClassifiesB s other x) (right : ClassifiesW s other y) : ClassifiesB s other (.and_b x y) := by
  cases typed with
  | and_b tx ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact classifyBinary false tx ty ax ay policy mat left right (fun rx ry => RowAgreement.andB tx ty ax ay mal nm rx ry)

end LeanMiniscript.Miniscript.Legacy
