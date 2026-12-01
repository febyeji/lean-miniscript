import LeanMiniscript.Extraction.LegacyBooleanRecoveryProofs
import LeanMiniscript.Extraction.LegacyThresholdDisclosureProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction TapscriptWitness CandidatePair

private abbrev childEval {t root} (s : Spend t root) (code : Script) (input alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) code input alt s.flags.script s.context

abbrev CheckedSlot {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) :=
  ∃ sig ∈ other, ∃ key ∈ f.keys, checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
    (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig key.bytes = .ok true

/-- A child row recovered from the concrete run, with its successful signature
check whenever the generator requires a signature on the true row. -/
structure CompetingRow {t root} (s : Spend t root) (other : Witness) (f : CoreFragment)
    (bit : Bool) (wire : Witness) : Prop where
  generated : generatedRow s.env f bit = some wire
  checked : bit = true → (satisfactionCandidates f s.env).unsignedSat = false → CheckedSlot s other f

/-- Invert either result of a B child on an arbitrary competitor suffix. -/
def ObservesB {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃xs alt out bs⦄, (∀ b ∈ xs, b ∈ other) → childEval s (compileConcrete f) xs alt = .success out bs →
    ∃ bit w tail, xs = w.reverse ++ tail ∧ out = boolToElement bit :: tail ∧ bs = alt ∧ CompetingRow s other f bit w

def ObservesW {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) : Prop :=
  ∀ ⦃saved xs alt out bs⦄, (∀ b ∈ xs, b ∈ other) → childEval s (compileConcrete f) (saved :: xs) alt = .success out bs →
    ∃ bit w tail, ∃ order : BaseWOutputOrder, xs = w.reverse ++ tail ∧
      out = order.outputs saved (boolToElement bit) ++ tail ∧ bs = alt ∧ CompetingRow s other f bit w

theorem ObservesB.recovers {t root other f} {s : Spend t root} (obs : ObservesB s other f) : Recovers s other f false := by
  intro w selected xs alt out bs seen ok rest final
  obtain ⟨top, rfl, truth⟩ := final
  obtain ⟨bit, v, tail, eq, shape, rfl, row⟩ := obs seen ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  obtain rfl : bit = true := by simpa using truth
  exact ⟨Option.some.inj (row.generated.symm.trans selected) ▸ eq, rfl⟩

theorem ObservesB.alt {t root other f} {s : Spend t root} (obs : ObservesB s other f) :
    ObservesW s other (.a f) := by
  intro saved xs alt out bs seen ok
  obtain ⟨_, _, result, input, rfl, rfl, child⟩ := evaluate_alt_child ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj input
  obtain ⟨bit, w, tail, shape, rfl, _, row⟩ := obs seen child
  exact ⟨bit, w, tail, .savedFirst, shape, rfl, rfl, ⟨row.generated, row.checked⟩⟩

theorem ObservesB.swap {t root other f ty} {s : Spend t root} (typed : HasType .p2wsh (.s f) ty)
    (allowed : fragmentAllowed f = true) (obs : ObservesB s other f) : ObservesW s other (.s f) := by
  intro saved xs alt out bs seen ok
  obtain ⟨_, arg, tail, result, input, rfl, rfl, child⟩ := evaluate_swap_child typed allowed ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj input
  have harg : arg ∈ other := seen _ (.head _)
  obtain ⟨bit, w, extra, frame, eq, _, row⟩ := obs (by simpa using harg) child
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  simp only [List.append_nil] at frame
  exact ⟨bit, w, tail, .resultFirst, by simp [← frame], rfl, rfl, ⟨row.generated, row.checked⟩⟩

private inductive ObservedRows {t root} (s : Spend t root) (other : Witness) :
    List CoreFragment → List Bool → List Witness → Prop where
  | nil : ObservedRows s other [] [] []
  | cons {f fs bit bits w ws} : CompetingRow s other f bit w → ObservedRows s other fs bits ws →
      ObservedRows s other (f :: fs) (bit :: bits) (w :: ws)

private theorem ObservedRows.choices {t root other fs bits blocks} {s : Spend t root}
    (rows : ObservedRows s other fs bits blocks) :
    ChoiceFrames (satisfactionCandidatesList fs s.env) bits blocks := by
  suffices extend : ∀ {pairs prior frames}, ChoiceFrames pairs prior frames →
      ChoiceFrames (pairs ++ satisfactionCandidatesList fs s.env) (prior ++ bits) (frames ++ blocks) from
    extend .nil
  induction rows with
  | nil => intro _ _ _ h; simpa [satisfactionCandidatesList] using h
  | @cons f fs bit bits w ws row _ ih =>
    intro pairs prior frames h
    cases bit
    · simpa [satisfactionCandidatesList, List.append_assoc] using ih (.snocDsat h row.generated)
    · simpa [satisfactionCandidatesList, List.append_assoc] using ih (.snocSat h row.generated)

private theorem ObservedRows.checkedAt {t root other fs bits blocks} {s : Spend t root}
    (rows : ObservedRows s other fs bits blocks) (i : Nat) (child : CoreFragment)
    (atChild : fs[i]? = some child) (bit : bits[i]? = some true)
    (signed : (satisfactionCandidates child s.env).unsignedSat = false) : CheckedSlot s other child := by
  induction rows generalizing i with
  | nil => simp at atChild
  | cons row _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atChild bit
      subst child
      exact row.checked bit signed
    | succ i => exact ih i atChild bit

theorem evaluate_add_bit {t root} (s : Spend t root) (order : BaseWOutputOrder) (bit : Bool) (n : Nat)
    (bound : n ≤ maxArithmeticScriptNatExclusive) {tail alt out bs}
    (ok : childEval s [.op .OP_ADD] (order.outputs (scriptNat n) (boolToElement bit) ++ tail) alt = .success out bs) :
    n < maxArithmeticScriptNatExclusive ∧ out = scriptNat (n + bit.toNat) :: tail ∧ bs = alt := by
  have db : decodeScriptNum (boolToElement bit) s.flags.script.minimalData maxArithmeticScriptNumBytes = .ok (bit.toNat : Int) :=
    (show boolToElement bit = scriptNat bit.toNat by cases bit <;> rfl) ▸
      decodeScriptNum_scriptNat_of_lt (by cases bit <;> decide) _
  cases d : decodeScriptNum (scriptNat n) s.flags.script.minimalData maxArithmeticScriptNumBytes with
  | error =>
    cases order <;> simp [BaseWOutputOrder.outputs, childEval, evaluate, decodeBinaryScriptNums, d, db, bind, Except.bind] at ok
  | ok a =>
    obtain ⟨small, rfl⟩ := nat_boundary_decode bound d
    refine ⟨small, ?_⟩
    cases order <;> simp [BaseWOutputOrder.outputs, childEval, evaluate, decodeBinaryScriptNums, d, db,
      bind, Except.bind, pure, Except.pure] at ok <;>
      exact ⟨by simpa [scriptNat, Int.add_comm] using ok.1.symm, ok.2.symm⟩

private theorem observeTail {t root other} {s : Spend t root} (fs : List CoreFragment)
    (observe : ∀ f ∈ fs, ObservesW s other f) {k n : Nat}
    (small : k < maxArithmeticScriptNatExclusive) (bound : n ≤ maxArithmeticScriptNatExclusive)
    {xs alt top rest bs} (seen : ∀ b ∈ xs, b ∈ other)
    (ok : childEval s (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL])
      (scriptNat n :: xs) alt = .success (top :: rest) bs) (truth : castToBool top = true) :
    ∃ bits blocks, ObservedRows s other fs bits blocks ∧ n + bits.count true = k ∧
      xs = (blocks.map Witness.toInitialStack).flatten ++ rest ∧ bs = alt := by
  induction fs generalizing n xs with
  | nil =>
    by_cases eq : scriptNum k = scriptNat n
    · have d := decodeScriptNum_scriptNat_of_lt small false
      rw [show scriptNat k = scriptNat n from eq] at d
      obtain ⟨_, same⟩ := nat_boundary_decode bound d
      simp [compileThreshTailWithKeyHash, childEval, evaluate, eq] at ok
      exact ⟨[], [], .nil, by simpa using (Int.ofNat.inj same).symm, ok.1.2, ok.2.symm⟩
    · simp [compileThreshTailWithKeyHash, childEval, evaluate, eq] at ok
      exact (by grind [show castToBool falseElement = false from rfl] : False).elim
  | cons f fs ih =>
    have ev : childEval s (compileConcrete f ++ ([.op .OP_ADD] ++
        (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL]))) (scriptNat n :: xs) alt =
        .success (top :: rest) bs := by simpa [compileConcrete, compileThreshTailWithKeyHash, List.append_assoc] using ok
    obtain ⟨mid, aux, child, afterChild⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ev
    obtain ⟨bit, w, tail, order, rfl, rfl, rfl, row⟩ := observe f (.head _) seen child
    obtain ⟨sum, aux, add, later⟩ := evaluate_append_success (.atom (by simp [NonConditional])) afterChild
    obtain ⟨strict, rfl, rfl⟩ := evaluate_add_bit s order bit n bound add
    have next : n + bit.toNat ≤ maxArithmeticScriptNatExclusive := by cases bit <;> simp <;> omega
    obtain ⟨bits, blocks, rows, count, frame, rfl⟩ := ih (fun c h => observe c (.tail _ h)) next
      (fun b h => seen b (List.mem_append_right _ h)) later
    exact ⟨bit :: bits, w :: blocks, .cons row rows, by cases bit <;> simp_all; omega,
      by simp [Witness.toInitialStack, frame, List.append_assoc], rfl⟩

/-- Run the first B and each W in source order, recover their rows and
signature checks, and use the final byte comparison to fix the true count. -/
theorem Recovers.threshold {t root other args k f fs} {s : Spend t root} (run : Run s)
    (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (path : FragmentPath (.thresh k (f :: fs)) root)
    (small : k < maxArithmeticScriptNatExclusive) (first : ObservesB s other f)
    (children : ∀ c ∈ fs, ObservesW s other c) : Recovers s other (.thresh k (f :: fs)) false := by
  intro w selected xs alt out bs seen ok rest ⟨top, eq, truth⟩
  subst out
  have ev : childEval s (compileConcrete f ++ (compileThreshTailWithKeyHash concreteKeyHash fs ++ [.pushNum k, .op .OP_EQUAL]))
      xs alt = .success (top :: rest) bs := by
    simpa [compileConcrete, compileWithKeyHash, compileThreshWithKeyHash, List.append_assoc] using ok
  obtain ⟨mid, aux, head, tail⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ev
  obtain ⟨bit, row, input, rfl, rfl, rfl, chosen⟩ := first seen head
  have repr : boolToElement bit = scriptNat bit.toNat := by cases bit <;> rfl
  rw [repr] at tail
  obtain ⟨bits, blocks, rows, count, frame, rfl⟩ := observeTail fs children small
    (by cases bit <;> decide : bit.toNat ≤ maxArithmeticScriptNatExclusive)
    (fun b h => seen b (List.mem_append_right _ h)) tail truth
  let allRows := ObservedRows.cons chosen rows
  let stack := ((row :: blocks).map Witness.toInitialStack).flatten
  have recovered : stack.reverse = w := threshold_row_agreement run gen reuse policy.strictEnc path selected
    allRows.choices (by cases bit <;> simp_all; omega) (by simp [stack, Witness.toInitialStack]) allRows.checkedAt
  rw [← recovered, List.reverse_reverse, frame]
  simp [stack, Witness.toInitialStack, List.append_assoc]

private theorem checksigOperands {t root} (s : Spend t root) (key : PubKey) {input alt out bs}
    (ok : childEval s [.op .OP_CHECKSIG] (key.bytes :: input) alt = .success out bs) :
    ∃ sig tail bit, input = sig :: tail ∧ out = boolToElement bit :: tail ∧ bs = alt ∧
      checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig (s.oracles .base s.compiled.bytes).checkSchnorrSig
        s.flags.script s.context sig key.bytes = .ok bit := by
  cases input with
  | nil => simp [childEval, evaluate] at ok
  | cons sig tail =>
    cases check : checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
        (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig key.bytes with
    | error => simp [childEval, evaluate, check] at ok
    | ok b =>
      simp [childEval, evaluate, check] at ok
      exact ⟨_, _, _, rfl, ok.1.symm, ok.2.symm, check⟩

private theorem signatureRow {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (null : s.flags.script.nullFail = true) (hashed : Bool) (key : PubKey) (member : key ∈ root.keys)
    {sig bit} (seen : sig ∈ other)
    (checked : checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig (s.oracles .base s.compiled.bytes).checkSchnorrSig
      s.flags.script s.context sig key.bytes = .ok bit) :
    CompetingRow s other (.c (if hashed then .pk_h key else .pk_k key)) bit (if hashed then [sig, key.bytes] else [sig]) := by
  constructor
  · cases bit with
    | true =>
      have lookup := mat.signature _ seen _ member checked
      cases hashed <;> simp [generatedRow, lookup, List.singleton]
    | false =>
      have empty : sig = falseElement := by
        apply ByteArray.size_eq_zero_iff.mp
        by_contra nonempty
        unfold checkSigWithEncoding at checked
        repeat' split at checked <;> try contradiction
        simp_all [nullFailSatisfied]
      cases hashed <;> simp [generatedRow, empty]
  · rintro rfl _
    exact ⟨sig, seen, key, by cases hashed <;> exact .head _, checked⟩

theorem ObservesB.pk {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (null : s.flags.script.nullFail = true) (key : PubKey) (member : key ∈ root.keys) :
    ObservesB s other (.c (.pk_k key)) := by
  intro xs alt out bs seen ok
  have step : childEval s [.op .OP_CHECKSIG] (key.bytes :: xs) alt = .success out bs := by
    simpa [childEval, compileConcrete, compileWithKeyHash, evaluate] using ok
  obtain ⟨sig, tail, bit, rfl, rfl, rfl, checked⟩ := checksigOperands s key step
  exact ⟨bit, [sig], tail, rfl, rfl, rfl, signatureRow mat null false key member (seen _ (.head _)) checked⟩

theorem ObservesB.pkh {t root other} {s : Spend t root} (mat : CompetingMaterial s other)
    (null : s.flags.script.nullFail = true) (key : PubKey) (member : key ∈ root.keys) :
    ObservesB s other (.c (.pk_h key)) := by
  intro xs alt out bs seen ok
  cases xs with
  | nil => simp [childEval, compileConcrete, compileWithKeyHash, evaluate] at ok
  | cons supplied xs =>
    have hash : (concreteKeyHash key).bytes = (s.oracles .base s.compiled.bytes).hash160 supplied := by
      by_contra bad
      simp [childEval, compileConcrete, compileWithKeyHash, evaluate, bad] at ok
    obtain rfl := mat.keyHash _ (seen _ (.head _)) _ member hash.symm
    have step : childEval s [.op .OP_CHECKSIG] (key.bytes :: xs) alt = .success out bs := by
      simpa [childEval, compileConcrete, compileWithKeyHash, evaluate, hash] using ok
    obtain ⟨sig, tail, bit, rfl, rfl, rfl, checked⟩ := checksigOperands s key step
    exact ⟨bit, [sig, key.bytes], tail, rfl, rfl, rfl,
      signatureRow mat null true key member (seen _ (.tail _ (.head _))) checked⟩

theorem ObservesB.multi {t root other args k keys} {s : Spend t root} (run : Run s)
    (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other) (policy : StandardCanonical s other)
    (path : FragmentPath (.multi k keys) root) (allowed : fragmentAllowed (.multi k keys) = true) :
    ObservesB s other (.multi k keys) := by
  intro xs alt out bs seen ok
  simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
  obtain ⟨⟨⟨positive, bound⟩, limit⟩, _⟩ := allowed
  obtain ⟨ss, tail, bit, rfl, count, rfl, rfl, matched, empty⟩ :=
    competing_multi_input bound limit rfl policy.nullDummy policy.nullFail ok
  have observed : ∀ sig ∈ ss, sig ∈ other := fun sig h => seen _ (List.mem_append_left _ h)
  refine ⟨bit, falseElement :: ss.reverse, tail, by simp [List.append_assoc], rfl, rfl, ?_⟩
  cases bit with
  | false =>
    have slots : ss = List.replicate k falseElement := List.eq_replicate_iff.mpr ⟨count, empty rfl⟩
    have valid : ¬ (k = 0 ∨ keys.length < k ∨ maxPubKeysPerMultiSig < keys.length) := by
      change ¬ (k = 0 ∨ keys.length < k ∨ 20 < keys.length)
      omega
    exact ⟨by simp [generatedRow, legacyMultiCandidates, valid, slots, List.replicate_succ], by simp⟩
  | true =>
    rw [← List.map_reverse] at matched
    obtain ⟨used, sub, fr⟩ := competing_multisig_frame run gen reuse policy.strictEnc observed
      (fun k h => path.keys k (List.mem_reverse.mp h)) matched
    obtain ⟨sig, hs⟩ := List.exists_mem_of_ne_nil ss (by rintro rfl; simp at count; omega)
    obtain ⟨key, hk, lookup⟩ := fr.origin hs
    have keyMem : key ∈ keys := List.mem_reverse.mp (sub.subset hk)
    obtain ⟨valid, enc⟩ := run.signature key (path.keys key keyMem) sig lookup
    rw [Spend.signingCode, if_pos policy.constScriptCode] at valid
    have check := checkSigWithEncoding_true (ecdsa := (s.oracles .base s.compiled.bytes).checkSig)
      (schnorr := (s.oracles .base s.compiled.bytes).checkSchnorrSig) (ctx := s.context) enc
      (show verifySigFor _ _ s.context sig key.bytes = true from (EcdsaTransaction.check_iff ..).mpr valid)
    obtain ⟨c, source, usable, _⟩ := signature_discloses_child_satisfaction run gen reuse policy.strictEnc path
      (observed _ hs) keyMem enc valid
    have sat : satisfy (.multi k keys) s.env = some c.witness := by
      simp only [satisfy, source, CandidateResult.usableWitness?, usable]
    rw [List.map_reverse] at matched
    have eq := multisig_row_eq run reuse path.keys (path.noDup run.typedKeys) sat observed count matched
      (fun _ hs _ hk enc valid => signature_in_child_satisfaction run gen reuse policy.strictEnc path sat hs hk enc valid)
    exact ⟨eq ▸ sat, fun _ _ => ⟨sig, observed _ hs, key, keyMem, check⟩⟩

/-- A threshold may mix CHECKSIG, key-hash and CHECKMULTISIG leaves. -/
inductive SignatureLeaf : CoreFragment → Prop where
  | pk (key) : SignatureLeaf (.c (.pk_k key))
  | pkh (key) : SignatureLeaf (.c (.pk_h key))
  | multi (k keys) : SignatureLeaf (.multi k keys)

theorem SignatureLeaf.observes {t root args other f} {s : Spend t root} (leaf : SignatureLeaf f)
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true) : ObservesB s other f := by
  cases leaf with
  | pk k => exact .pk mat policy.nullFail k (path.keys _ (.head _))
  | pkh k => exact .pkh mat policy.nullFail k (path.keys _ (.head _))
  | multi k keys => exact .multi run gen reuse policy path allowed

/-- Children whose actual executions identify their generated rows on a competitor. -/
def ObservableConditions {t root} (s : Spend t root) (family : CoreFragment → Prop) : Prop :=
  ∀ {args other}, satisfyFinal root s.env = some args → Reuse s args other → StandardCanonical s other →
    CompetingMaterial s other → ∀ {x}, family x → FragmentPath x root → fragmentAllowed x = true → ObservesB s other x

theorem threshold_p2sh_unique_of_observes {k f fs family} (s : Spend .p2sh (.thresh k (f :: fs))) (run : Run s)
    (key : CoreKeyPathChecker) (head : family f)
    (children : ∀ c ∈ fs, ∃ x, family x ∧ (c = .a x ∨ c = .s x)) (observe : ObservableConditions s family) :
    Claim s key .standardCanonicalNonMalleability := by
  apply p2sh_unique_of_competing_recovery s run key
  intro args other gen reuse policy mat
  have allowed := s.compiled.allowed
  simp only [fragmentAllowed, Bool.and_eq_true, decide_eq_true_eq] at allowed
  have first := observe gen reuse policy mat head (.of_threshold_member k (.head _) .here)
    (permittedMember allowed.2 _ (.head _))
  apply Recovers.threshold run gen reuse policy .here allowed.1.2 first
  intro c member
  have path := FragmentPath.of_threshold_member k (List.mem_cons_of_mem f member) (.here (target := c))
  have ac := permittedMember allowed.2 c (List.mem_cons_of_mem f member)
  obtain ⟨x, leaf, rfl | rfl⟩ := children c member
  · exact (observe gen reuse policy mat leaf ((FragmentPath.wrapper .a .here).trans path) ac).alt
  · have typed := s.compiled.typed
    generalize s.compiled.ty = parentType at typed
    cases typed with
    | thresh _ _ _ types shape _ _ =>
      obtain ⟨_, sw, _⟩ := threshold_rest_member_type types shape _ member
      exact ObservesB.swap sw ac (observe gen reuse policy mat leaf ((FragmentPath.wrapper .s .here).trans path) ac)

/-- At fixed redeem bytes, standard canonical competitors for mixed
signature thresholds have exactly the generated scriptSig. -/
theorem signature_threshold_p2sh_unique {k f fs} (s : Spend .p2sh (.thresh k (f :: fs))) (run : Run s)
    (key : CoreKeyPathChecker) (head : SignatureLeaf f)
    (children : ∀ c ∈ fs, ∃ x, SignatureLeaf x ∧ (c = .a x ∨ c = .s x)) :
    Claim s key .standardCanonicalNonMalleability :=
  threshold_p2sh_unique_of_observes s run key head children fun {_ _} gen reuse policy mat {_} leaf =>
    leaf.observes run gen reuse policy mat

end LeanMiniscript.Miniscript.Legacy
