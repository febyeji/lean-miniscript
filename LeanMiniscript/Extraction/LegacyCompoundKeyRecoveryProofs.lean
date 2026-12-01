import LeanMiniscript.Extraction.LegacyTypedCompetingProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction TapscriptWitness

private abbrev evalAt {t root} (s : Spend t root) (f : CoreFragment) (xs alt : Stack) :=
  evaluate (s.oracles .base s.compiled.bytes) (compileConcrete f) xs alt s.flags.script s.context

/-- The executed path of a K child up to its enclosing CHECKSIG. The last
stack parameter starts at the signature slot. Each guard records its own
consumed arguments and execution on the actual competing stack. -/
inductive KeyExecution {t root} (s : Spend t root) (alt : Stack) (key : PubKey) :
    CoreFragment → Stack → Stack → Prop where
  | pk (rest) : KeyExecution s alt key (.pk_k key) rest rest
  | pkh (rest) : KeyExecution s alt key (.pk_h key) (key.bytes :: rest) rest
  | andV {x y consumed mid rest} :
      evalAt s x (consumed ++ mid) alt = .success mid alt →
      KeyExecution s alt key y mid rest → KeyExecution s alt key (.and_v x y) (consumed ++ mid) rest
  | andor {x y z consumed mid rest} (bit : Bool) :
      evalAt s x (consumed ++ mid) alt = .success (boolToElement bit :: mid) alt →
      KeyExecution s alt key (if bit then y else z) mid rest →
      KeyExecution s alt key (.andor x y z) (consumed ++ mid) rest

theorem KeyExecution.member {t root alt key f xs rest} {s : Spend t root}
    (trace : KeyExecution s alt key f xs rest) : key ∈ f.keys := by
  induction trace with
  | pk | pkh => exact .head _
  | andV _ _ ih => exact List.mem_append_right _ ih
  | andor bit _ _ ih => cases bit <;> simp_all [CoreFragment.keys]

theorem KeyExecution.suffix {t root alt key f xs rest} {s : Spend t root}
    (trace : KeyExecution s alt key f xs rest) : ∃ consumed, xs = consumed ++ rest := by
  induction trace with
  | pk => exact ⟨[], rfl⟩
  | pkh => exact ⟨[_], rfl⟩
  | andV _ _ ih | andor _ _ _ ih =>
    obtain ⟨consumed, rfl⟩ := ih
    exact ⟨_ ++ consumed, List.append_assoc .. |>.symm⟩

/-- On a competing stack, any permitted K expression returns the key of its
executed PK or PKH leaf above the unconsumed arguments. PKH uses the key-hash
binding for the competing item in that position. -/
theorem typed_key_execution {t root f ty other} {s : Spend t root}
    (mat : CompetingMaterial s other) (dummy : s.flags.script.nullDummy = true)
    (null : s.flags.script.nullFail = true) (typed : HasType .p2wsh f ty) (base : ty.base = .K)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    {xs alt out bs} (seen : ∀ b ∈ xs, b ∈ other) (ok : evalAt s f xs alt = .success out bs) :
    ∃ key rest, KeyExecution s alt key f xs rest ∧ out = key.bytes :: rest ∧ bs = alt := by
  have bounded (b) (h : b ∈ xs) := mat.bound b (seen b h)
  cases typed <;> try contradiction
  case pk_k k =>
    simp [evalAt, compileConcrete, compileWithKeyHash, evaluate] at ok
    exact ⟨k, xs, .pk _, ok.1.symm, ok.2.symm⟩
  case pk_h k =>
    cases xs with
    | nil => simp [evalAt, compileConcrete, compileWithKeyHash, evaluate] at ok
    | cons b tail =>
      have hash : (concreteKeyHash k).bytes = (s.oracles .base s.compiled.bytes).hash160 b := by
        by_contra bad
        simp [evalAt, compileConcrete, compileWithKeyHash, evaluate, bad] at ok
      obtain rfl := mat.keyHash b (seen _ (.head _)) k (keys _ (.head _)) hash.symm
      simp [evalAt, compileConcrete, compileWithKeyHash, evaluate, hash] at ok
      exact ⟨k, tail, .pkh _, ok.1.symm, ok.2.symm⟩
  case and_v x y mx ty tx ty' branch =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨consumed, mid, rfl, guard, chosen⟩ := evaluate_andV_children tx ax dummy null bounded ok
    obtain ⟨key, rest, trace, result⟩ := typed_key_execution mat dummy null ty' base ay
      (fun k h => keys k (List.mem_append_right _ h)) (fun b h => seen b (List.mem_append_right _ h)) chosen
    exact ⟨key, rest, .andV guard trace, result⟩
  case andor x y z mx ty tz tx _ unit hy hz branch eq =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    obtain ⟨consumed, mid, bit, rfl, guard, chosen⟩ := evaluate_andor_children tx unit ax dummy null bounded ok
    have inside (b) (h : b ∈ mid) := seen b (List.mem_append_right _ h)
    cases bit with
    | true =>
      obtain ⟨key, rest, trace, result⟩ := typed_key_execution mat dummy null hy base ay
        (fun k h => keys k (List.mem_append_left _ (List.mem_append_right _ h))) inside chosen
      exact ⟨key, rest, .andor true guard trace, result⟩
    | false =>
      obtain ⟨key, rest, trace, result⟩ := typed_key_execution mat dummy null hz (eq ▸ base) az
        (fun k h => keys k (List.mem_append_right _ h)) inside chosen
      exact ⟨key, rest, .andor false guard trace, result⟩
termination_by sizeOf f

/-- For a compound c: expression, the signature consumed by CHECKSIG comes
from the competitor, the key comes from the executed K leaf, and NULLFAIL
fixes the signature bytes on a false result. -/
theorem compound_checksig_input {t root f m other} {s : Spend t root}
    (mat : CompetingMaterial s other) (dummy : s.flags.script.nullDummy = true)
    (null : s.flags.script.nullFail = true) (typed : HasType .p2wsh f ⟨.K,m⟩)
    (allowed : fragmentAllowed f = true) (keys : ∀ k ∈ f.keys, k ∈ root.keys)
    {xs alt out bs} (seen : ∀ b ∈ xs, b ∈ other) (ok : evalAt s (.c f) xs alt = .success out bs) :
    ∃ key sig rest bit, KeyExecution s alt key f xs (sig :: rest) ∧ sig ∈ other ∧
      out = boolToElement bit :: rest ∧ bs = alt ∧
      checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
        (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig key.bytes = .ok bit ∧
      (if bit then s.env.signatureFor key = some sig else sig = falseElement) := by
  obtain ⟨mid, aux, first, last⟩ := evaluate_append_success (compileConcrete_balancedControlFlow f) ok
  obtain ⟨key, rest, trace, rfl, rfl⟩ := typed_key_execution mat dummy null typed rfl allowed keys seen first
  cases rest with
  | nil => simp [evaluate] at last
  | cons sig tail =>
    obtain ⟨consumed, eq⟩ := trace.suffix
    have mem := seen sig (eq ▸ List.mem_append_right consumed (.head tail))
    simp only [evaluate] at last
    split at last <;> try contradiction
    rename_i bit check
    refine ⟨key, sig, tail, bit, trace, mem, (ExecResult.success.inj last).1.symm,
      (ExecResult.success.inj last).2.symm, check, ?_⟩
    cases bit with
    | true => exact mat.signature sig mem key (keys _ trace.member) check
    | false =>
      apply ByteArray.size_eq_zero_iff.mp
      by_contra nonempty
      unfold checkSigWithEncoding at check
      repeat' split at check <;> try contradiction
      simp_all [nullFailSatisfied]

/-- A disclosed signature for an andor arm fixes the generator's choice at
this node, even when the environment offers signatures for both arms. -/
theorem checked_andor_arm {t root x y z args other expected sig key} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (strict : s.flags.script.strictEncoding = true) (path : FragmentPath (.andor x y z) root)
    (bit : Bool) (hk : key ∈ (if bit then y else z).keys) (seen : sig ∈ other)
    (check : checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
      (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig key.bytes = .ok true)
    (selected : satisfy (.andor x y z) s.env = some expected) :
    ∃ u v, generatedRow s.env x bit = some u ∧ satisfy (if bit then y else z) s.env = some v ∧
      expected = Witness.combine u v := by
  have member : key ∈ (CoreFragment.andor x y z).keys := by cases bit <;> simp_all [CoreFragment.keys]
  have enc := P2WSHNonMalleabilityInversion.encoding_of_checkSigWithEncoding_ok check
  have valid := (EcdsaTransaction.check_iff s.tx s.i.val s.amount .base s.compiled.bytes sig key.bytes s.context.sigHash).mp
    (P2WSHNonMalleabilitySubcase.verifySigFor_of_checkSigWithEncoding_true check)
  have published := signature_in_child_satisfaction run gen reuse strict path selected seen member enc valid
  have source {child w b} (sub : FragmentPath child (.andor x y z)) (row : generatedRow s.env child b = some w)
      (mem : sig ∈ w) : key ∈ child.keys := by
    have material : TapscriptWitness.Material child s.env sig := by
      cases b
      · exact (candidates_material child s.env).2 _ row _ mem
      · exact satisfy_material row _ mem
    exact (checked_source_signature run reuse strict seen (path.keys _ member) (sub.trans path).keys
      (sub.trans path).locks material enc valid).1
  obtain ⟨nxy, _, apartZ⟩ := List.pairwise_append.mp (path.noDup run.typedKeys)
  obtain ⟨_, _, apartY⟩ := List.pairwise_append.mp nxy
  rcases CandidateResult.select_usableWitness_cases selected with left | right
  · obtain ⟨u, v, hu, hv, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp left
    cases bit with
    | true => exact ⟨u, v, hu, hv, rfl⟩
    | false =>
      exfalso
      apply apartZ key _ key hk rfl
      rcases List.mem_append.mp published with hit | hit
      · exact List.mem_append_right _ (source (.thenBranch .here) (b := true) hv hit)
      · exact List.mem_append_left _ (source (.condition .here) (b := true) hu hit)
  · obtain ⟨u, v, hu, hv, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp right
    cases bit with
    | false => exact ⟨u, v, hu, hv, rfl⟩
    | true =>
      exfalso
      rcases List.mem_append.mp published with hit | hit
      · exact apartZ key (List.mem_append_right _ hk) key (source (.elseBranch .here) (b := true) hv hit) rfl
      · exact apartY key (source (.condition .here) (b := false) hu hit) key hk rfl

/-- V guards need true-row recovery. An andor guard needs agreement with
the generated row for the bit it actually returned. -/
inductive KeyGuards {t root} (s : Spend t root) (other : Witness) : CoreFragment → Prop where
  | pk (key) : KeyGuards s other (.pk_k key)
  | pkh (key) : KeyGuards s other (.pk_h key)
  | andV {x y} : Recovers s other x true → KeyGuards s other y → KeyGuards s other (.and_v x y)
  | andor {x y z} :
      (∀ {w bit xs rest alt}, generatedRow s.env x bit = some w → (∀ b ∈ xs, b ∈ other) →
        evalAt s x xs alt = .success (boolToElement bit :: rest) alt → xs = w.reverse ++ rest) →
      KeyGuards s other y → KeyGuards s other z → KeyGuards s other (.andor x y z)

private theorem KeyGuards.recover {t root f args other} {s : Spend t root}
    (guards : KeyGuards s other f) (run : Run s) (gen : satisfyFinal root s.env = some args)
    (reuse : Reuse s args other) (strict : s.flags.script.strictEncoding = true)
    (path : FragmentPath f root) {alt key xs sig rest w} (trace : KeyExecution s alt key f xs (sig :: rest))
    (seen : ∀ b ∈ xs, b ∈ other) (selected : satisfy f s.env = some w)
    (lookup : s.env.signatureFor key = some sig)
    (check : checkSigWithEncoding (s.oracles .base s.compiled.bytes).checkSig
      (s.oracles .base s.compiled.bytes).checkSchnorrSig s.flags.script s.context sig key.bytes = .ok true) :
    xs = w.reverse ++ rest := by
  induction guards generalizing xs w with
  | pk k =>
    cases trace
    simp [lookup, List.singleton] at selected
    simp [← selected]
  | pkh k =>
    cases trace
    simp [lookup] at selected
    simp [← selected]
  | andV left _ ih =>
    cases trace with
    | andV guard tail =>
      obtain ⟨u, v, hu, hv, rfl⟩ := CandidateResult.combine_usableWitness_iff.mp selected
      have eq := (left hu seen guard _ rfl).1
      have right := ih ((FragmentPath.right .and_v .here).trans path) tail (fun b h => seen b (List.mem_append_right _ h)) hv
      simpa [Witness.combine, List.append_assoc, ← right] using eq
  | andor first _ _ iy iz =>
    cases trace with
    | @andor _ _ _ consumed mid _ bit guard tail =>
      have inside (b) (h : b ∈ mid) := seen b (List.mem_append_right _ h)
      obtain ⟨p, tailEq⟩ := tail.suffix
      obtain ⟨u, v, hu, hv, rfl⟩ := checked_andor_arm run gen reuse strict path bit tail.member
        (inside sig (tailEq ▸ List.mem_append_right p (.head rest))) check selected
      have eq := first hu seen guard
      have right : mid = v.reverse ++ rest := by
        cases bit
        · exact iz ((FragmentPath.elseBranch .here).trans path) tail inside hv
        · exact iy ((FragmentPath.thenBranch .here).trans path) tail inside hv
      simpa [Witness.combine, List.append_assoc, ← right] using eq

/-- Recover a successful compound CHECKSIG by following its verified guards
and its selected andor arms back to the final key and signature. -/
theorem Recovers.compoundKey {t root f m args other} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (typed : HasType .p2wsh f ⟨.K,m⟩) (allowed : fragmentAllowed f = true)
    (guards : KeyGuards s other f) : Recovers s other (.c f) false := by
  intro w selected xs alt out bs seen ok rest final
  obtain ⟨top, shape, truth⟩ := final
  subst out
  obtain ⟨key, sig, tail, bit, trace, _, shape, rfl, check, lookup⟩ :=
    compound_checksig_input mat policy.nullDummy policy.nullFail typed allowed path.keys seen ok
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  obtain rfl : bit = true := by simpa using truth
  exact ⟨guards.recover run gen reuse policy.strictEnc path trace seen selected lookup check, rfl⟩

/-- K expressions with arbitrary nesting of and_v and andor. The condition
family is a parameter so new two-row recovery proofs can be used at any depth. -/
inductive CompoundKeyProgram (condition : CoreFragment → Prop) : CoreFragment → Prop where
  | pk (key) : CompoundKeyProgram condition (.pk_k key)
  | pkh (key) : CompoundKeyProgram condition (.pk_h key)
  | andV {x y} : ConjunctionProgram x true → CompoundKeyProgram condition y →
      CompoundKeyProgram condition (.and_v x y)
  | andor {x y z} : condition x → CompoundKeyProgram condition y → CompoundKeyProgram condition z →
      CompoundKeyProgram condition (.andor x y z)

theorem CompoundKeyProgram.guards {t root f args other condition} {s : Spend t root}
    (prog : CompoundKeyProgram condition f) (run : Run s) (gen : satisfyFinal root s.env = some args)
    (reuse : Reuse s args other) (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    (path : FragmentPath f root) (allowed : fragmentAllowed f = true)
    (observe : ∀ {x}, condition x → FragmentPath x root → fragmentAllowed x = true → ObservesB s other x) :
    KeyGuards s other f := by
  induction prog with
  | pk => exact .pk _
  | pkh => exact .pkh _
  | andV guard _ ih =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact .andV (guard.recovers run gen reuse policy mat ((FragmentPath.left .and_v .here).trans path) ax)
      (ih ((FragmentPath.right .and_v .here).trans path) ay)
  | andor guard _ _ iy iz =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    apply KeyGuards.andor _ (iy ((FragmentPath.thenBranch .here).trans path) ay)
      (iz ((FragmentPath.elseBranch .here).trans path) az)
    intro w bit xs rest alt genGuard seen execGuard
    obtain ⟨actual, row, tail, eq, out, _, obs⟩ := observe guard ((FragmentPath.condition .here).trans path) ax seen execGuard
    obtain ⟨eqBit, rfl⟩ := List.cons.inj out
    obtain rfl : bit = actual := by simpa using congrArg castToBool eqBit
    exact Option.some.inj (obs.generated.symm.trans genGuard) ▸ eq

theorem compound_key_p2sh_unique_of_observes {f family} (s : Spend .p2sh (.c f)) (run : Run s)
    (key : CoreKeyPathChecker) (prog : CompoundKeyProgram family f) (observe : ObservableConditions s family) :
    Claim s key .standardCanonicalNonMalleability := by
  apply p2sh_unique_of_competing_recovery s run key
  intro args other gen reuse policy mat
  have typed := s.compiled.typed
  generalize s.compiled.ty = ty at typed
  cases typed with
  | c_wrap tx =>
    have path : FragmentPath f (.c f) := .wrapper .c .here
    intro w selected xs alt out bs seen ok rest final
    exact Recovers.compoundKey run gen reuse policy mat path tx s.compiled.allowed
      (prog.guards run gen reuse policy mat path s.compiled.allowed (observe gen reuse policy mat)) selected seen ok rest final

/-- Standard P2SH byte uniqueness for compound keys with PK, PKH and multisig
conditions. Verified guards may contain hash locks, timelocks and conjunctions. -/
theorem compound_key_p2sh_unique {f} (s : Spend .p2sh (.c f)) (run : Run s) (key : CoreKeyPathChecker)
    (prog : CompoundKeyProgram SignatureLeaf f) : Claim s key .standardCanonicalNonMalleability :=
  compound_key_p2sh_unique_of_observes s run key prog fun {_ _} gen reuse policy mat {_} leaf =>
    leaf.observes run gen reuse policy mat

end LeanMiniscript.Miniscript.Legacy
