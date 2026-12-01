import LeanMiniscript.Extraction.LegacyCanonicalRecoveryProofs
import LeanMiniscript.Extraction.LegacyBareProfileProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

private theorem choice_keys (ks : List PubKey) (last : PubKey) : (keyChoice ks last).keys = ks ++ [last] := by
  induction ks <;> simp_all [keyChoice, CoreFragment.keys]

private theorem choice_cost (ks : List PubKey) (last : PubKey) : staticOpCount (keyChoice ks last) = 4 * ks.length + 1 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change nonPushOpCount (((compileConcrete (.c (.pk_k k)) ++ [.op .OP_IFDUP, .op .OP_NOTIF]) ++
      compileConcrete (keyChoice ks last)) ++ [.op .OP_ENDIF]) = _
    simp only [nonPushOpCount_append, List.length_cons]
    change 1 + 2 + staticOpCount (keyChoice ks last) + 1 = _
    omega

private theorem publishedChoice (ks : List PubKey) (last : PubKey) (env : SatEnv) {w}
    (gen : satisfy (keyChoice ks last) env = some w) :
    ∃ n k sig, (ks ++ [last])[n]? = some k ∧ env.signatureFor k = some sig ∧
      w.reverse = List.replicate n falseElement ++ [sig] := by
  induction ks generalizing w with
  | nil =>
    cases h : env.signatureFor last with
    | none => simp [keyChoice, h] at gen
    | some b =>
      obtain rfl : w = [b] := by simpa [keyChoice, h, List.singleton, eq_comm] using gen
      exact ⟨0, last, b, rfl, h, rfl⟩
  | cons j js ih =>
    rcases CandidateResult.select_usableWitness_cases gen with hj | rest
    · cases h : env.signatureFor j with
      | none => simp [keyCandidates, h, CandidateResult.usableWitness?] at hj
      | some b =>
        have eq : w = [b] := by simpa [keyCandidates, h, CandidateResult.usableWitness?, CandidateResult.usable, eq_comm] using hj
        exact ⟨0,j,b,rfl,h, by simp [eq]⟩
    · obtain ⟨u,v,hu,hv,rfl⟩ := CandidateResult.combine_usableWitness_iff.mp rest
      have eq : u = [falseElement] := by simpa [keyCandidates, CandidateResult.usableWitness?, CandidateResult.usable, eq_comm] using hu
      obtain ⟨n,k,sig,atKey,sel,stack⟩ := ih hv
      exact ⟨n+1,k,sig,atKey,sel,by simp [eq, Witness.combine, stack, List.replicate_succ]⟩

private abbrev check {t f} (s : Spend t f) (k : PubKey) (sig : ByteArray) :=
  pkCheck s.flags.script s.context s.oracles s.compiled.bytes sig k.bytes

private abbrev seg {t f} (s : Spend t f) :=
  runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context

private theorem readKey {t f} (s : Spend t f) (k : PubKey) (valid : fragmentAllowed (.c (.pk_k k)) = true)
    (st post : RuntimeState) (active : st.conditions.all id = true)
    (room : st.stack.length + st.altStack.length + 1 ≤ 1000) (fits : st.operationCount + 1 ≤ 201)
    (ok : seg s (compileConcrete (.c (.pk_k k))) st = .ok post) :
    ∃ b rest v, st.stack = b :: rest ∧ check s k b = .ok v ∧
      post = {st with stack := boolToElement v :: rest, operationCount := st.operationCount + 1} := by
  change runSegment _ _ _ _ _ = _ at ok
  rw [pk_active_result s k valid st active room fits] at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · exact ⟨_, _, _, by assumption, by assumption, (Except.ok.inj ok).symm⟩

private theorem acceptedChoice {t f} (s : Spend t f) (ks : List PubKey) (last : PubKey)
    (allowed : fragmentAllowed (keyChoice ks last) = true)
    (members : ∀ e ∈ compileConcrete (keyChoice ks last), e ∈ compileConcrete f)
    (nullFail : s.flags.script.nullFail = true) (st out : RuntimeState) (active : st.conditions.all id = true)
    (room : st.stack.length + st.altStack.length + 1 ≤ 1000)
    (fits : st.operationCount + (4 * ks.length + 1) ≤ 201)
    (run : seg s (compileConcrete (keyChoice ks last)) st = .ok out) (top : ByteArray)
    (singleton : out.stack = [top]) (truth : castToBool top = true) :
    ∃ n k sig, (ks ++ [last])[n]? = some k ∧ check s k sig = .ok true ∧
      st.stack = List.replicate n falseElement ++ [sig] := by
  induction ks generalizing st out with
  | nil =>
    obtain ⟨sig, rest, v, input, ck, rfl⟩ := readKey s last allowed st out active room fits run
    change boolToElement v :: rest = [top] at singleton
    obtain ⟨val, rfl⟩ := List.cons.inj singleton
    rw [← val] at truth
    cases v <;> first | contradiction | exact ⟨0,last,sig,rfl,ck,input⟩
  | cons j js ih =>
    let y := keyChoice js last
    obtain ⟨valid, ay⟩ := Bool.and_eq_true_iff.mp allowed
    have ym (e) (mem : e ∈ compileConcrete y) := members e (by
      change e ∈ ((compileConcrete (.c (.pk_k j)) ++ [.op .OP_IFDUP, .op .OP_NOTIF]) ++ compileConcrete y) ++ _
      exact List.mem_append_left _ (List.mem_append_right _ mem))
    have layout : compileConcrete (keyChoice (j :: js) last) =
        compileConcrete (.c (.pk_k j)) ++ ([.op .OP_IFDUP, .op .OP_NOTIF] ++ compileConcrete y ++ [.op .OP_ENDIF]) := by
      simp [keyChoice, y, compileConcrete, compileWithKeyHash]
    have first : ∃ mid, seg s (compileConcrete (.c (.pk_k j))) st = .ok mid := by
      rw [layout, seg, runSegment_append] at run
      cases h : runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context
          (compileConcrete (.c (.pk_k j))) st with
      | error e => simp [h, Except.bind] at run
      | ok mid => exact ⟨mid, h⟩
    obtain ⟨mid, hx⟩ := first
    simp only [List.length_cons] at fits
    obtain ⟨sig, rest, v, input, ck, eq⟩ := readKey s j valid st mid active room (by omega) hx
    let guard := {st with stack := rest, operationCount := st.operationCount + 1}
    have firstRun : seg s (compileConcrete (.c (.pk_k j))) st = .ok {guard with stack := boolToElement v :: rest} :=
      hx.trans (congrArg Except.ok eq)
    rw [input, List.length_cons] at room
    have guardRoom : guard.stack.length + guard.altStack.length + 2 ≤ 1000 := by dsimp [guard]; omega
    cases v with
    | true =>
      have bound := choice_cost js last
      have h := shortCircuit_left_segment s.compiled ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context rfl
        true (.c (.pk_k j)) y ym st guard trueElement rfl firstRun active guardRoom
        (by change st.operationCount + 1 + 2 + staticOpCount (keyChoice js last) + 1 ≤ 201; omega)
      have same := Except.ok.inj (run.symm.trans h)
      rw [same] at singleton
      change trueElement :: rest = [top] at singleton
      exact ⟨0,j,sig,rfl,ck, by simpa [(List.cons.inj singleton).2] using input⟩
    | false =>
      obtain ⟨afterChild, hy, stack⟩ := shortCircuit_right_of_ok (o := ⟨s.oracles .base,s.compiled.bytes⟩)
        (flags := s.flags.script) (ctx := s.context) rfl true (.c (.pk_k j)) y st guard out falseElement rfl firstRun
        active guardRoom (by change st.operationCount + 1 + 2 ≤ 201; omega) run
      obtain ⟨n,k,b,atKey,pass,slots⟩ := ih ay ym (st := _) (out := afterChild)
        (by simp [guard, active]) (by dsimp [guard]; omega)
        (by change st.operationCount + 1 + 2 + (4 * js.length + 1) ≤ 201; omega)
        hy (stack.trans singleton)
      change rest = _ at slots
      exact ⟨n+1,k,b,atKey,pass, by simp [input, slots, pkCheck_false_empty s nullFail ck, List.replicate_succ]⟩

/-- For standard P2SH, CLEANSTACK ends the argument vector at the first
successful key and NULLFAIL fixes all previous slots. The only signature
disclosed by a final witness identifies that key in the duplicate-free list. -/
theorem keyChoice_unique {ks last} (s : Spend .p2sh (keyChoice ks last)) (run : Run s)
    (key : CoreKeyPathChecker) : Claim s key .standardCanonicalNonMalleability := by
  apply (p2sh_recovery_iff s key (run.p2sh rfl)).mpr
  intro args other _ framed _ standard generated reuse st top exec _ stack truth
  obtain ⟨n,k,sig,atKey,selected,pub⟩ := publishedChoice ks last s.env (satisfyFinal_some_satisfy generated)
  obtain ⟨_,_,bound⟩ := consensus_satisfaction_op_bound s.compiled
  rw [← nonPushOpCount_compileForResourceAnalysis, ← nonPushOpCount_compileConcrete] at bound
  have cost := choice_cost ks last
  unfold staticOpCount at cost
  obtain ⟨m,j,b,atOther,ck,obs⟩ := acceptedChoice s ks last s.compiled.allowed (fun _ h => h)
    standard.nullFail _ st rfl (by have room := framed.2 rfl; simp; omega) (by simp; omega) exec top stack truth
  change other.reverse = _ at obs
  have bj : b ∈ other := List.mem_reverse.mp (by simp [obs])
  have member {n k} (h : (ks ++ [last])[n]? = some k) : k ∈ (keyChoice ks last).keys :=
    (choice_keys ks last) ▸ List.mem_of_getElem? h
  obtain ⟨unchanged, _, accepts⟩ := (pk_transaction_iff ..).mp ck
  rw [LegacyDeletion.unchanged_of_zero _ _ (unchanged standard.constScriptCode)] at accepts
  have inPub := List.mem_reverse.mpr (reuse.signature b bj j (member atOther) accepts)
  rw [pub] at inPub
  have eqSig : b = sig := by
    rcases List.mem_append.mp inPub with empty | hit
    · have eq := (List.mem_replicate.mp empty).2
      exact (accepts.1 (eq ▸ rfl)).elim
    · simpa using hit
  subst sig
  have eqKey := reuse.uniqueKey b bj j (member atOther) k (member atKey) accepts (run.signature k (member atKey) b selected).1
  subst j
  have nodup := run.typedKeys
  rw [CoreFragment.NoDuplicateKeys, choice_keys] at nodup
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atOther
  obtain rfl := (List.getElem?_inj lt nodup).mp (atOther.trans atKey.symm)
  simpa using congrArg List.reverse (obs.trans pub.symm)

private theorem choiceProgram (ks : List PubKey) (last : PubKey) : KeyBranchProgram (keyChoice ks last) true := by
  induction ks with
  | nil => exact .pk last
  | cons k ks ih => exact .orD (.pk k) ih

theorem choiceSatisfaction (t : Target) : Obligation .choice t .satisfaction := by
  rintro _ ⟨ks, last, rfl⟩ s run key
  exact (keyBranchProgram_claims s run key (choiceProgram ks last)).1

theorem choiceDissatisfaction (t : Target) : Obligation .choice t .dissatisfaction := by
  rintro _ ⟨ks, last, rfl⟩ s run key
  exact (keyBranchProgram_claims s run key (choiceProgram ks last)).2.1

theorem choiceResourceLimits (t : Target) : Obligation .choice t .resourceLimits := by
  rintro _ ⟨ks, last, rfl⟩ s run key
  exact (keyBranchProgram_claims s run key (choiceProgram ks last)).2.2

theorem choiceStandardCanonicalNonMalleability (t : Target) :
    Obligation .choice t .standardCanonicalNonMalleability := by
  rintro _ ⟨ks, last, rfl⟩ s run key
  cases t with
  | p2sh => exact keyChoice_unique s run key
  | bare => exact bareStandardCanonicalNonMalleability _ trivial s run key

end LeanMiniscript.Miniscript.Legacy
