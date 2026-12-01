import LeanMiniscript.Extraction.LegacyMultiSpendProofs
import LeanMiniscript.Extraction.LegacySignatureRecoveryProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

private theorem ordered_match {env : SatEnv} {sigs keys} (rel : OrderedMultiSignatures env sigs keys)
    (v : StackElement → StackElement → ByteArray → Bool) (f : ScriptFlags) (ctx : TxContext)
    (valid : ∀ key ∈ keys, ∀ sig, env.signatureFor key = some sig → v sig key.bytes ctx.sigHash = true)
    (enc : ∀ source ∈ keys, ∀ sig, env.signatureFor source = some sig →
      ∀ key ∈ keys, checkSigEncodingFor f ctx.sigVersion sig key.bytes = .ok ()) :
    checkMultiSigFor v f ctx sigs (keys.map PubKey.bytes) = .ok true := by
  induction keys generalizing sigs with
  | nil =>
    have h := rel.length_le
    cases sigs <;> simp_all [checkMultiSigFor]
  | cons key keys ih =>
    cases sigs with
    | nil => simp [checkMultiSigFor]
    | cons sig sigs =>
      obtain ⟨source, hs, lookup⟩ := rel.headSelected
      have encoded := enc source hs sig lookup key (.head _)
      have good := fun j (hj : j ∈ keys) => valid j (.tail _ hj)
      have tailEnc := fun j (hj : j ∈ keys) s h p (hp : p ∈ keys) => enc j (.tail _ hj) s h p (.tail _ hp)
      rw [List.map_cons, checkMultiSigFor, encoded]
      cases matched : v sig key.bytes ctx.sigHash with
      | true =>
        have next := rel.consumeCurrent
        simpa [bind, Except.bind, Nat.not_lt.mpr next.length_le] using ih next good tailEnc
      | false =>
        have next : OrderedMultiSignatures env (sig :: sigs) keys := by
          cases rel with
          | skip r => exact r
          | take selected _ => rw [valid _ (.head _) _ selected] at matched; contradiction
        have enough := next.length_le
        simp only [List.length_cons] at enough
        simpa [bind, Except.bind, Nat.not_lt.mpr enough] using ih next good tailEnc

private theorem empty_match (keys : List PubKey) {n : Nat} (pos : 0 < n)
    (v : StackElement → StackElement → ByteArray → Bool) (f : ScriptFlags) (ctx : TxContext)
    (invalid : ∀ key ∈ keys, v falseElement key.bytes ctx.sigHash = false)
    (enc : ∀ key ∈ keys, checkSigEncodingFor f ctx.sigVersion falseElement key.bytes = .ok ()) :
    checkMultiSigFor v f ctx (List.replicate n falseElement) (keys.map PubKey.bytes) = .ok false := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  induction keys with
  | nil => simp [List.replicate_succ, checkMultiSigFor]
  | cons k ks ih =>
    have tail := ih (fun j h => invalid j (.tail _ h)) (fun j h => enc j (.tail _ h))
    rw [List.replicate_succ, List.map_cons, checkMultiSigFor, enc _ (.head _), invalid _ (.head _)]
    simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · simpa only [List.replicate_succ] using tail

private theorem base_rekey {f : ScriptFlags} {sig fromKey toKey : ByteArray}
    (a : checkSigEncodingFor f .base sig fromKey = .ok ())
    (b : checkSigEncodingFor f .base falseElement toKey = .ok ()) :
    checkSigEncodingFor f .base sig toKey = .ok () := by
  cases h : checkSignatureEncoding f sig <;>
    simp [checkSigEncodingFor, checkECDSAEncoding, h, bind, Except.bind, pure, Except.pure] at a b ⊢
  simp [b]

private theorem clean_many (bytes : ByteArray) (sigs : Stack)
    (clean : ∀ s ∈ sigs, coreFindAndDelete bytes (coreSignaturePush s) = (bytes, 0)) :
    removeSignatures bytes sigs = (bytes, 0) := by
  rw [LegacyDeletion.removeSignatures_eq]
  induction sigs with
  | nil => rfl
  | cons sig sigs ih =>
    have h := clean _ (.head _)
    rw [LegacyDeletion.coreFindAndDelete_eq] at h
    simp [LegacyDeletion.deletePushes, h, ih fun s hs => clean s (.tail _ hs)]

private theorem members {env : SatEnv} {sigs keys} (r : OrderedMultiSignatures env sigs keys) :
    ∀ sig ∈ sigs, ∃ key ∈ keys, env.signatureFor key = some sig := by
  induction r with
  | nil => simp
  | skip _ ih =>
    intro s hs
    obtain ⟨k, hk, h⟩ := ih s hs
    exact ⟨k, .tail _ hk, h⟩
  | take selected _ ih =>
    intro s hs; rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, .head _, selected⟩
    · obtain ⟨k, hk, h⟩ := ih s hs
      exact ⟨k, .tail _ hk, h⟩

private theorem chosen {k keys env args} (sat : satisfy (.multi k keys) env = some args) :
    ∃ inner, args = falseElement :: inner.reverse ∧ inner.length = k ∧ OrderedMultiSignatures env inner keys.reverse := by
  change (legacyMultiCandidates k keys env).sat.usableWitness? = some args at sat
  unfold legacyMultiCandidates at sat
  split at sat
  · contradiction
  obtain ⟨inner, selected, wire⟩ := CandidateResult.finalizeLegacyMulti_usableWitness_iff.mp sat
  obtain ⟨_, trace⟩ := CandidatePair.selectExactly_choiceTrace selected
  obtain ⟨rel, count⟩ := trace.toOrderedMultiSignatures
  exact ⟨inner, wire, count, rel⟩

theorem multi_satisfaction_top {k keys env w} (positive : 0 < k) (gen : satisfy (.multi k keys) env = some w) :
    ∃ top tail j, w.reverse = top :: tail ∧ j ∈ keys ∧ env.signatureFor j = some top := by
  obtain ⟨sigs, rfl, count, rel⟩ := chosen gen
  cases sigs with
  | nil => simp at count; omega
  | cons sig rest =>
    obtain ⟨j, mem, selected⟩ := members rel sig (.head _)
    exact ⟨sig, rest ++ [falseElement], j, by simp, List.mem_reverse.mp mem, selected⟩

private theorem verdict {t k keys} (s : Spend t (.multi k keys)) (run : Run s)
    (key : CoreKeyPathChecker) (args : Witness) (fr : s.Framed args) :
    s.verdict key args = (executeCoreScript s.flags s.context s.oracles
      {scriptBytes := s.compiled.bytes, stack := args.reverse}).bind (stackVerdict s.flags) := by
  obtain ⟨native, p2sh⟩ := multi_output_shape s.compiled
  exact canonical_base_verdict _ _ _ _ _ _ _ fr.1 native (fun _ => p2sh)
    (fun h => ⟨run.p2sh h, fr.2 h, rfl⟩)

/-- Both generated rows for an active multisig child check the signatures
against the enclosing transaction scriptCode. The prefix reaches a peak
of k signatures, one dummy, n keys and two counts. -/
theorem generated_multi_frame {t root k keys} (s : Spend t root) (run : Run s)
    (allowed : fragmentAllowed (.multi k keys) = true) (member : ∀ j ∈ keys, j ∈ root.keys)
    (value verify : Bool) (verified : verify = true → value = true) {args}
    (gen : (if value then satisfy (.multi k keys) s.env else dissatisfy (.multi k keys) s.env) = some args) :
    args.length = k + 1 ∧ BaseFrame s (compileConcrete (if verify then .v (.multi k keys) else .multi k keys))
      args.reverse (if verify then [] else [boolToElement value]) (1 + keys.length) (k + keys.length + 3) := by
  obtain ⟨pos, ub, limit, _⟩ : 1 ≤ k ∧ k ≤ keys.length ∧ keys.length ≤ 20 ∧
      ∀ j ∈ keys, KeyEncoding.validatePublicKey j.bytes = true := by simpa [fragmentAllowed, and_assoc] using allowed
  cases value with
  | true =>
    obtain ⟨inner, rfl, count, rel⟩ := chosen gen
    refine ⟨by simp [count], ?_⟩
    simp only [List.reverse_cons, List.reverse_reverse]
    have clean : removeSignatures s.compiled.bytes inner = (s.compiled.bytes, 0) := by
      apply clean_many
      intro sig hs
      obtain ⟨k, hk, lookup⟩ := members rel sig hs
      exact run.scriptCode sig (.inr ⟨k, member k (List.mem_reverse.mp hk), lookup⟩)
    apply BaseFrame.multi s allowed inner count true verify verified
    · simp [clean]
    · rw [clean, ← List.map_reverse]
      apply ordered_match rel
      · intro j hj sig sel
        exact (EcdsaTransaction.check_iff ..).mpr (run.signature j (member j (List.mem_reverse.mp hj)) sig sel).1
      · intro j hj sig sel k hk
        exact base_rekey (run.signature j (member j (List.mem_reverse.mp hj)) sig sel).2
          (run.emptyEncoding k (member k (List.mem_reverse.mp hk)))
    · exact .inl rfl
  | false =>
    have argsEq : args = falseElement :: (List.replicate k falseElement).reverse := by
      simpa [dissatisfy, satisfactionCandidates, legacyMultiCandidates, Nat.ne_of_gt pos,
        Nat.not_lt.mpr ub, maxPubKeysPerMultiSig, Nat.not_lt.mpr limit, CandidateResult.usable,
        CandidateResult.usableWitness?, List.replicate_succ] using gen.symm
    subst args
    refine ⟨by simp, ?_⟩
    simp only [List.reverse_cons, List.reverse_reverse]
    apply BaseFrame.multi s allowed _ (by simp) false verify verified
    · intro on
      apply congrArg Prod.snd (clean_many _ _ ?_)
      intro sig hs
      exact run.scriptCode sig (.inl ⟨List.eq_of_mem_replicate hs, on⟩)
    · rw [← List.map_reverse]
      apply empty_match _ pos
      · intro _ _; rfl
      · intro j hj; exact run.emptyEncoding j (member j (List.mem_reverse.mp hj))
    · right; right
      intro sig h
      rw [List.eq_of_mem_replicate h]
      rfl

private theorem generated_verdict {t k keys} (s : Spend t (.multi k keys)) (run : Run s)
    (key : CoreKeyPathChecker) {args} (fr : s.Framed args) (value : Bool)
    (gen : (if value then satisfy (.multi k keys) s.env else dissatisfy (.multi k keys) s.env) = some args) :
    s.verdict key args = if value then .ok () else .error (.script .evalFalse) := by
  obtain ⟨_, ub, limit, _⟩ := multi_params s.compiled
  obtain ⟨_, segment⟩ := generated_multi_frame s run s.compiled.allowed (fun _ h => h) value false (by simp) gen
  let st : RuntimeState := {stack := [], altStack := [], weight := 0}
  have h := segment st rfl (by dsimp [st]; omega) (by dsimp [st]; omega)
  rw [compiled_segment_verdict s key args fr run.p2sh, ← TransactionOracleTrace.family_eq_spec]
  simp only [st, Spend.oracles, List.append_nil, Nat.zero_add, Bool.false_eq_true, ↓reduceIte] at h
  rw [h]
  cases value <;> simp [finishSegment, stackVerdict, requireTruthy, Except.bind, bind]
  rfl

theorem multiSatisfaction (t : Target) : Obligation .multi t .satisfaction := by
  rintro _ ⟨_, _, rfl⟩ s run key args fr sat
  exact generated_verdict s run key fr true (satisfyFinal_some_satisfy sat)

theorem multiDissatisfaction (t : Target) : Obligation .multi t .dissatisfaction := by
  rintro _ ⟨_, _, rfl⟩ s run key args fr dsat
  exact generated_verdict s run key fr false dsat

theorem multiResourceLimits (t : Target) : Obligation .multi t .resourceLimits := by
  rintro _ ⟨k,keys,rfl⟩ s run key args fr (sat|dsat) e failed
  · rw [generated_verdict s run key fr true sat] at failed
    contradiction
  · rw [multiDissatisfaction t _ ⟨k,keys,rfl⟩ s run key args fr dsat] at failed
    cases failed
    rfl

open P2WSHNonMalleabilityInversion in
private theorem usedFrame {P : StackElement → PubKey → Prop} {f : ScriptFlags} {ctx : TxContext}
    (v : StackElement → StackElement → ByteArray → Bool) (keys : List PubKey) (ss : Stack)
    (pair : ∀ s ∈ ss, ∀ k ∈ keys, checkSigEncodingFor f ctx.sigVersion s k.bytes = .ok () →
      v s k.bytes ctx.sigHash = true → P s k)
    (matched : checkMultiSigFor v f ctx ss (keys.map PubKey.bytes) = .ok true) :
    ∃ used, used.Sublist keys ∧ SignatureFrame P ss used := by
  induction keys generalizing ss with
  | nil => cases ss <;> first | exact ⟨[], .slnil, .nil⟩ | simp [checkMultiSigFor] at matched
  | cons k ks ih =>
    cases ss with
    | nil => exact ⟨[], List.nil_sublist _, .nil⟩
    | cons s ss =>
      cases encoded : checkSigEncodingFor f ctx.sigVersion s k.bytes with
      | error => simp [checkMultiSigFor, encoded, bind, Except.bind] at matched
      | ok u =>
        cases u
        cases ok : v s k.bytes ctx.sigHash <;>
          simp only [List.map_cons, checkMultiSigFor, encoded, ok, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind] at matched
        case false =>
          split at matched
          · contradiction
          · obtain ⟨used, sub, fr⟩ := ih _ (fun s hs j hj => pair s hs j (.tail _ hj)) matched
            exact ⟨used, sub.cons _, fr⟩
        case true =>
          split at matched
          · contradiction
          · obtain ⟨used, sub, fr⟩ := ih _ (fun s hs j hj => pair s (.tail _ hs) j (.tail _ hj)) matched
            exact ⟨k :: used, sub.cons_cons _, .cons (pair _ (.head _) _ (.head _) encoded ok) fr⟩

open P2WSHNonMalleabilityInversion in
/-- A successfully matched BASE multisig child consumes signatures in
key order. Each slot is the environment lookup for a key of this child,
under the enclosing spend's transaction scriptCode and disclosure premises. -/
theorem competing_multisig_frame {t root} {s : Spend t root} (run : Run s) {args other}
    (generated : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) {sigs : Stack} {keys : List PubKey}
    (observed : ∀ sig ∈ sigs, sig ∈ other) (members : ∀ k ∈ keys, k ∈ root.keys)
    (matched : checkMultiSigFor (s.oracles .base s.compiled.bytes).checkSig s.flags.script s.context
      sigs (keys.map PubKey.bytes) = .ok true) :
    ∃ used, used.Sublist keys ∧ SignatureFrame (fun sig k => s.env.signatureFor k = some sig) sigs used := by
  apply usedFrame _ keys sigs ?_ matched
  intro sig hs k hk encoded checked
  have valid := (EcdsaTransaction.check_iff ..).mp checked
  have disclosed := reuse.signature sig (observed sig hs) k (members k hk) valid
  have material := TapscriptWitness.satisfy_material (satisfyFinal_some_satisfy generated) sig disclosed
  exact (checked_source_signature run reuse strict (observed sig hs) (members k hk)
    (fun _ h => h) (fun _ h => h) material encoded valid).2

private theorem invert {t k keys} (s : Spend t (.multi k keys)) (run : Run s)
    (key : CoreKeyPathChecker) (args : Witness) (fr : s.Framed args) (policy : StandardCanonical s args)
    (accepted : s.verdict key args = .ok ()) :
    ∃ ss, args = falseElement :: ss.reverse ∧ ss.length = k ∧
      checkMultiSigFor (s.oracles .base s.compiled.bytes).checkSig s.flags.script s.context
        ss (keys.map PubKey.bytes).reverse = .ok true := by
  let input := args.reverse
  have depth : input.length ≤ 1000 := by
    have d := fr.1.depth
    cases t <;> simp [Target.arguments, input] at d ⊢ <;> omega
  rw [verdict s run key _ fr, execute_multi s.compiled _ _ _ _ depth] at accepted
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  rename_i enough
  let ss := input.take k
  let remaining := input.drop k
  let ops : CheckMultiSigOperands := ⟨(keys.map PubKey.bytes).reverse, ss, remaining.head?, remaining.tail⟩
  change ((multiResult (s.oracles .base) s.flags.script s.context s.compiled.bytes ops).mapError _).bind _ = _ at accepted
  have length : k ≤ input.length := Nat.le_of_not_gt enough
  have count : ss.length = k := by simp only [ss, List.length_take, Nat.min_eq_left length]
  have parts : ss ++ remaining = input := List.take_append_drop ..
  cases deleted : removeSignatures s.compiled.bytes ss with
  | mk code n =>
    have del : removeSignatures s.compiled.bytes ops.signatures = (code,n) := deleted
    by_cases guard : 0 < n
    · simp [multiResult, del, guard, policy.constScriptCode, bind, Except.bind, Except.mapError,
        throw, throwThe, MonadExceptOf.throw] at accepted
    have eq : code = s.compiled.bytes := by
      have eq := LegacyDeletion.removeSignatures_unchanged (sigs := ss) (b := s.compiled.bytes) (by simp [deleted, Nat.eq_zero_of_not_pos guard])
      simpa [deleted] using eq
    subst code
    have ctxEq : {s.context with sigVersion := .base, taproot := none} = s.context := rfl
    unfold multiResult at accepted
    simp only [del, Nat.eq_zero_of_not_pos guard, ctxEq, bind, Except.bind] at accepted
    cases ck : checkMultiSigFor (s.oracles .base s.compiled.bytes).checkSig s.flags.script s.context
        ops.signatures ops.pubkeys with
    | error => simp [ck, Except.mapError] at accepted
    | ok v =>
      have truth : ∀ b : Bool, castToBool (boolToElement b) = b := by decide
      cases rem : remaining with
      | nil =>
        by_cases ok : v = true ∨ nullFailSatisfied s.flags.script ss <;> simp [ck, ops, rem, ok, checkMultiSigDummy, Except.mapError,
          throw, throwThe, MonadExceptOf.throw] at accepted
      | cons dummy rest =>
        by_cases validDummy : dummy = falseElement
        · subst dummy
          have okDummy : checkMultiSigDummy s.flags.script (some falseElement) = .ok () := by
            simp [checkMultiSigDummy, nullDummySatisfied, stackElementEq, falseElement]
          have check : checkMultiSigFor (s.oracles .base s.compiled.bytes).checkSig s.flags.script s.context
              ss (keys.map PubKey.bytes).reverse = .ok v := ck
          by_cases nf : nullFailSatisfied s.flags.script ss <;> cases v <;> cases rest <;>
            simp [ops, check, rem, okDummy, nf, bind, Except.bind, Except.mapError, pure, Except.pure, stackVerdict,
              requireTruthy, truth, policy.cleanStack, throw, throwThe, MonadExceptOf.throw] at accepted
          all_goals exact ⟨ss, by simpa [input, rem] using (congrArg List.reverse parts).symm, count, check⟩
        · have bad : stackElementEq dummy falseElement = false := by
            cases dummy; simpa [stackElementEq, falseElement, ByteArray.mk.injEq] using validDummy
          have badDummy : checkMultiSigDummy s.flags.script (some dummy) = .error .nullDummy := by
            simp [checkMultiSigDummy, nullDummySatisfied, policy.nullDummy, bad]
          by_cases ok : v = true ∨ nullFailSatisfied s.flags.script ss <;> simp [ck, ops, rem, ok, badDummy, Except.mapError, throw,
            throwThe, MonadExceptOf.throw] at accepted

open P2WSHRecovery P2WSHNonMalleabilityInversion in
/-- A multisig match using signatures disclosed in this child's own row
recovers the complete row in wire order, including the historical dummy. -/
theorem multisig_row_eq {t root k keys} {s : Spend t root} (run : Run s) {args other own ss}
    (reuse : Reuse s args other) (pathKeys : ∀ j ∈ keys, j ∈ root.keys) (nd : keys.Nodup)
    (selectedRow : satisfy (.multi k keys) s.env = some own)
    (observed : ∀ sig ∈ ss, sig ∈ other) (count : ss.length = k)
    (matched : checkMultiSigFor (s.oracles .base s.compiled.bytes).checkSig s.flags.script s.context
      ss (keys.map PubKey.bytes).reverse = .ok true)
    (disclose : ∀ sig ∈ other, ∀ j ∈ keys, checkSigEncodingFor s.flags.script .base sig j.bytes = .ok () →
      EcdsaTransaction.Accepts s.tx s.i.val s.amount .base s.compiled.bytes sig j.bytes → sig ∈ own) :
    falseElement :: ss.reverse = own := by
  obtain ⟨inner, published, count', ordered⟩ := chosen selectedRow
  obtain ⟨selected, sub, selectedFrame⟩ := ordered_frame ordered
  have lookup (sig) (hs : sig ∈ ss) (j) (hj : j ∈ keys.reverse)
      (encoded : checkSigEncodingFor s.flags.script .base sig j.bytes = .ok ())
      (ok : (s.oracles .base s.compiled.bytes).checkSig sig j.bytes s.context.sigHash = true) :
      s.env.signatureFor j = some sig ∧ j ∈ selected := by
    have valid := (EcdsaTransaction.check_iff ..).mp ok
    have mem := observed sig hs
    have disclosed := disclose sig mem j (List.mem_reverse.mp hj) encoded valid
    rw [published] at disclosed
    rcases List.mem_cons.mp disclosed with empty | sigMem
    · exact (valid.1 (empty ▸ rfl)).elim
    obtain ⟨source, hsrc, sel⟩ := selectedFrame.origin (List.mem_reverse.mp sigMem)
    have member := List.mem_reverse.mp (sub.subset hsrc)
    have eq := reuse.uniqueKey sig mem j (pathKeys _ (List.mem_reverse.mp hj)) source (pathKeys _ member)
      valid (run.signature source (pathKeys _ member) sig sel).1
    exact eq ▸ ⟨sel, hsrc⟩
  rw [← List.map_reverse] at matched
  obtain ⟨used, usedSub, usedFrame⟩ := usedFrame _ keys.reverse ss lookup matched
  have splitFrame {a : Stack} {b : List PubKey} (h : SignatureFrame
      (fun sig j => s.env.signatureFor j = some sig ∧ j ∈ selected) a b) :
      SignatureFrame (fun sig j => s.env.signatureFor j = some sig) a b ∧ b ⊆ selected := by
    induction h with
    | nil => exact ⟨.nil, List.nil_subset _⟩
    | cons ok tail ih =>
      exact ⟨.cons ok.1 ih.1, fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ ok.2) (ih.2 ·)⟩
  obtain ⟨fr, incl⟩ := splitFrame usedFrame
  have same := (sublist_of_common usedSub sub (by simpa [List.Nodup, List.pairwise_reverse, ne_comm] using nd) incl).eq_of_length
    ((frame_length fr).symm.trans (count.trans (count'.symm.trans (frame_length selectedFrame))))
  subst selected
  rw [published, frame_eq fr selectedFrame]

open P2WSHRecovery P2WSHNonMalleabilityInversion in
theorem multiStandardCanonicalNonMalleability (t : Target) : Obligation .multi t .standardCanonicalNonMalleability := by
  rintro _ ⟨k,keys,rfl⟩ s run key args other _ fr _ policy sat reuse accepted
  obtain ⟨ss, wire, count, matched⟩ := invert s run key other fr policy accepted
  apply congrArg s.scriptSig
  rw [wire]
  exact multisig_row_eq run reuse (fun _ h => h) run.typedKeys (satisfyFinal_some_satisfy sat)
    (fun sig h => by simp [wire, h]) count matched (fun sig mem j hk _ => reuse.signature sig mem j hk)

end LeanMiniscript.Miniscript.Legacy
