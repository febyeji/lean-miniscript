import LeanMiniscript.Extraction.LegacyGeneratedBranchProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Psbt

/-- Executing equal canonical push scripts recovers the same arguments. In
P2SH the common last item is the fixed redeem script. -/
theorem framed_scriptSig_eq_iff {t f} (s : Spend t f) {a b : Witness}
    (ha : s.Framed a) (hb : s.Framed b) : s.scriptSig a = s.scriptSig b ↔ a = b := by
  refine ⟨fun eq => ?_, congrArg s.scriptSig⟩
  have first := (ha.1.execute_arguments s.context s.oracles).2
  have second := (hb.1.execute_arguments s.context s.oracles).2
  change executeCoreScript _ _ _ {scriptBytes := s.scriptSig a} = _ at first
  rw [eq] at first
  have same := congrArg List.reverse (Except.ok.inj (first.symm.trans second))
  cases t <;> simpa [Target.arguments] using same

private theorem clean_stack_iff {flags : CoreVerificationFlags} (clean : flags.cleanStack = true) (stack : Stack) :
    stackVerdict flags stack = .ok () ↔ ∃ top, stack = [top] ∧ castToBool top = true := by
  cases stack with
  | nil => simp [stackVerdict, requireTruthy, bind, Except.bind]
  | cons b bs =>
    cases bs <;> cases h : castToBool b <;>
      simp [stackVerdict, requireTruthy, h, clean, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Under CLEANSTACK a canonical P2SH spend succeeds exactly when execution
of its BASE redeem script closes all conditionals with one truthy item. -/
theorem p2sh_clean_verdict_iff {f} (s : Spend .p2sh f) (key : CoreKeyPathChecker) {args}
    (fr : s.Framed args) (p2sh : s.flags.p2sh = true) (clean : s.flags.cleanStack = true) :
    s.verdict key args = .ok () ↔ ∃ out top,
      runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context (compileConcrete f)
        {stack := args.reverse, altStack := [], weight := 0} = .ok out ∧
      out.conditions = [] ∧ out.stack = [top] ∧ castToBool top = true := by
  rw [compiled_segment_verdict s key args fr (fun _ => p2sh), ← TransactionOracleTrace.family_eq_spec]
  change (((runSegment ⟨s.oracles .base, s.compiled.bytes⟩ _ _ _ _).bind finishSegment).bind _) = _ ↔ _
  cases h : runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context (compileConcrete f)
      {stack := args.reverse, altStack := [], weight := 0} with
  | error => simp [Except.bind]
  | ok st =>
    cases cs : st.conditions <;> simp [Except.bind, finishSegment, cs, clean_stack_iff clean]

/-- Recovery over the fixed redeem script is equivalent to the registered
P2SH uniqueness claim. Framing fixes the serializer, StandardCanonical
supplies relay policy, and Reuse constrains the competitor's material. -/
theorem p2sh_recovery_iff {f} (s : Spend .p2sh f) (key : CoreKeyPathChecker) (p2sh : s.flags.p2sh = true) :
    Claim s key .standardCanonicalNonMalleability ↔
      ∀ args other, s.Framed args → s.Framed other → StandardCanonical s args → StandardCanonical s other →
        satisfyFinal f s.env = some args → Reuse s args other →
        ∀ st top, runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context (compileConcrete f)
          {stack := other.reverse, altStack := [], weight := 0} = .ok st →
          st.conditions = [] → st.stack = [top] → castToBool top = true → other = args := by
  constructor
  · intro claim args other fa fo sa so gen reuse st top run closed stack truth
    apply (framed_scriptSig_eq_iff s fo fa).mp
    exact claim args other fa fo sa so gen reuse
      ((p2sh_clean_verdict_iff s key fo p2sh so.cleanStack).mpr ⟨st, top, run, closed, stack, truth⟩)
  · intro recover args other fa fo sa so gen reuse ok
    obtain ⟨st, top, run, closed, stack, truth⟩ := (p2sh_clean_verdict_iff s key fo p2sh so.cleanStack).mp ok
    exact congrArg s.scriptSig (recover args other fa fo sa so gen reuse st top run closed stack truth)

end LeanMiniscript.Miniscript.Legacy
