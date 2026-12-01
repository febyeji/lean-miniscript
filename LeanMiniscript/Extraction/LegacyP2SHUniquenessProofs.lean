import LeanMiniscript.Extraction.LegacyCompetingBranchProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction TapscriptWitness

private abbrev TypedEvidence {t root} (s : Spend t root) (other : Witness) (f : CoreFragment) (base : BaseType) :=
  if base = .W then WEvidence s other f else BranchEvidence s other f base

private theorem constantEvidence {t root other} (s : Spend t root) (bit : Bool) :
    BranchEvidence s other (if bit then .one else .zero) .B := by
  intro xs alt out bs _ ok
  cases bit <;> simp [branchSuffix, compileConcrete, compileWithKeyHash, evaluate] at ok
  all_goals obtain ⟨rfl,rfl⟩ := ok
  all_goals refine ⟨[], xs, _, rfl, rfl, rfl, ⟨⟨?_, ?_⟩, ?_⟩⟩
  all_goals first
    | intro _ m hm h; cases hm; contradiction
    | simp [branchValue, generatedRow, CandidatePair.unsignedSat, CandidateResult.usable,
        show castToBool (scriptNum 0) = false from rfl, show castToBool (scriptNum 1) = true from rfl]

private theorem timelockEvidence {t root other} {s : Spend t root} (run : Run s) (relative : Bool) (n : Nat)
    (allowed : fragmentAllowed (lockFragment relative n) = true) :
    BranchEvidence s other (lockFragment relative n) .B := by
  intro xs alt out bs _ ok
  obtain ⟨rfl,rfl,on,sat⟩ := competing_timelock run relative n allowed (by simpa [branchSuffix] using ok)
  refine ⟨[], xs, _, rfl, rfl, rfl, ?_⟩
  simp only [branchValue, reduceCtorEq, ↓reduceIte, on]
  refine ⟨⟨?_, ?_⟩, by intro off; contradiction⟩
  · simp [CandidatePair.unsignedSat, sat, CandidateResult.usable]
  · intro expected gen _
    simpa [generatedRow, satisfy, sat, CandidateResult.usable, CandidateResult.usableWitness?] using gen

private theorem hashEvidence {t root other m} {s : Spend t root} (l : HashLock) (policy : StandardCanonical s other)
    (mat : CompetingMaterial s other) (typed : HasType .p2wsh l.fragment ⟨.B,m⟩)
    (allowed : fragmentAllowed l.fragment = true) (member : l ∈ root.hashLocks) :
    BranchEvidence s other l.fragment .B := by
  apply BranchEvidence.of_classifies typed allowed policy mat (ClassifiesB.hash mat l member)
  intro _ _ _ _ _ _ _ _ hm forced
  cases l <;> cases hm <;> contradiction

private theorem keyEvidence {t root other} {s : Spend t root} (hashed : Bool) (k : PubKey)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other) (hk : k ∈ root.keys) :
    BranchEvidence s other (if hashed then .pk_h k else .pk_k k) .K := by
  intro xs alt out bs seen ok
  have obs : ObservesB s other (.c (if hashed then .pk_h k else .pk_k k)) := by
    cases hashed
    · exact ObservesB.pk mat policy.nullFail k hk
    · exact ObservesB.pkh mat policy.nullFail k hk
  obtain ⟨b, w, rest, eq, rfl, rfl, row⟩ := obs seen ok
  refine ⟨w, rest, _, eq, rfl, rfl, ?_⟩
  simp only [branchValue, reduceCtorEq, ↓reduceIte, castToBool_boolToElement]
  exact ⟨⟨row.checked, fun gen _ => Option.some.inj (row.generated.symm.trans gen)⟩,
    fun _ _ hm forced => by cases hashed <;> cases hm <;> contradiction⟩

private theorem checksigEvidence {t root f other} {s : Spend t root} (child : BranchEvidence s other f .K) :
    BranchEvidence s other (.c f) .B := by
  intro xs alt out bs seen ok
  obtain ⟨w, rest, v, eq, shape, rfl, row⟩ := child seen (by simpa [branchSuffix, compileConcrete, compileWithKeyHash] using ok)
  refine ⟨w, rest, v, eq, shape, rfl, ⟨⟨row.hit, fun gen exc => row.agrees gen fun off => ?_⟩, ?_⟩⟩
  · obtain ⟨⟨_, hm, e⟩, no⟩ := exc off
    cases hm with | c hx => exact ⟨⟨_, hx, e⟩, no⟩
  · intro off _ hm forced
    cases hm with | c hx => exact row.forced off hx forced

private theorem typedEvidence {t root other args} {s : Spend t root}
    (run : Run s) (gen : satisfyFinal root s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other)
    {f ty} (typed : HasType .p2wsh f ty) (allowed : fragmentAllowed f = true) (path : FragmentPath f root) :
    TypedEvidence s other f ty.base := by
  obtain ⟨_, rootMal, rootNm, _⟩ := run.malleability
  obtain ⟨_, m, _, mal, nm⟩ := child_static_of_path path s.compiled.typed rootMal rootNm
  have sub {g gt} (p : FragmentPath g f) (ct : HasType .p2wsh g gt)
      (allow : fragmentAllowed g = true) (smaller : sizeOf g < sizeOf f := by decreasing_tactic) : TypedEvidence s other g gt.base :=
    typedEvidence run gen reuse policy mat ct allow (p.trans path)
  have parent := typed
  cases typed with
  | one => exact constantEvidence s true
  | zero => exact constantEvidence s false
  | after n => exact timelockEvidence run false n allowed
  | older n => exact timelockEvidence run true n allowed
  | pk_k k => exact keyEvidence false k policy mat (path.keys _ (.head _))
  | pk_h k => exact keyEvidence true k policy mat (path.keys _ (.head _))
  | sha256 h => exact hashEvidence (.sha256 h) policy mat parent allowed (path.locks _ (.head _))
  | hash256 h => exact hashEvidence (.hash256 h) policy mat parent allowed (path.locks _ (.head _))
  | ripemd160 h => exact hashEvidence (.ripemd160 h) policy mat parent allowed (path.locks _ (.head _))
  | hash160 h => exact hashEvidence (.hash160 h) policy mat parent allowed (path.locks _ (.head _))
  | or_i | d_wrap | multi_a => contradiction
  | multi =>
    apply BranchEvidence.of_classifies parent allowed policy mat
      (ClassifiesB.of_observes (ObservesB.multi run gen reuse policy path allowed))
    intro _ _ _ _ _ _ _ _ hm forced
    cases hm; contradiction
  | c_wrap tx => exact checksigEvidence (sub (.wrapper .c .here) tx allowed)
  | j_wrap tx _ => exact BranchEvidence.sizeGuard mat (sub (.wrapper .j .here) tx allowed)
  | v_wrap tx => exact BranchEvidence.verify (sub (.wrapper .v .here) tx allowed)
  | n_wrap tx => exact BranchEvidence.normalize (sub (.wrapper .n .here) tx allowed)
  | a_wrap tx => exact BranchEvidence.alt (sub (.wrapper .a .here) tx allowed)
  | s_wrap tx _ => exact BranchEvidence.swap (sub (.wrapper .s .here) tx allowed) parent allowed
  | @and_v x y mx ty tx tty branch =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    cases mal with
    | and_v hx _ =>
      have left := sub (.left .and_v .here) tx ax
      have right := sub (.right .and_v .here) tty ay
      obtain ⟨base, mods⟩ := ty
      cases base <;> first | contradiction | exact BranchEvidence.andV tx ax hx left right
  | and_b tx ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact BranchEvidence.binary false run gen reuse policy path parent mal nm allowed
      (sub (.left .and_b .here) tx ax) (sub (.right .and_b .here) ty ay)
  | or_b tx _ ty _ =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact BranchEvidence.binary true run gen reuse policy path parent mal nm allowed
      (sub (.left .or_b .here) tx ax) (sub (.right .or_b .here) ty ay)
  | or_c tx _ _ ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact BranchEvidence.shortCircuit false run gen reuse policy path parent mal nm ax
      (sub (.left .or_c .here) tx ax) (sub (.right .or_c .here) ty ay)
  | or_d tx _ _ ty =>
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp allowed
    exact BranchEvidence.shortCircuit true run gen reuse policy path parent mal nm ax
      (sub (.left .or_d .here) tx ax) (sub (.right .or_d .here) ty ay)
  | @andor x y z mx ty tz tx _ _ tty ttz branch same =>
    obtain ⟨axy, az⟩ := Bool.and_eq_true_iff.mp allowed
    obtain ⟨ax, ay⟩ := Bool.and_eq_true_iff.mp axy
    have cond : BranchEvidence s other x .B := sub (.condition .here) tx ax
    have yes := sub (.thenBranch .here) tty ay
    have no := sub (.elseBranch .here) ttz az
    rw [← same] at no
    obtain ⟨base, mods⟩ := ty
    cases base <;> first | contradiction |
      exact BranchEvidence.andor run gen reuse policy mat path parent mal nm allowed cond.classifies yes no
  | @thresh k x xs mx ts tx _ _ typedTail shape _ _ =>
    obtain ⟨ax, axs⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2
    have head : BranchEvidence s other x .B := sub (FragmentPath.of_threshold_member k (.head _) .here) tx ax
    have children (y) (mem : y ∈ xs) : ClassifiesW s other y := by
      obtain ⟨_, ct, _, _⟩ := threshold_rest_member_type typedTail shape y mem
      have ev := sub (FragmentPath.of_threshold_member k (List.mem_cons_of_mem x mem) .here) ct
        (permittedMember axs y mem) (by have h := List.sizeOf_lt_of_mem mem; simp_wf; omega)
      exact WEvidence.classifies ev
    apply BranchEvidence.of_classifies parent allowed policy mat
      (ClassifiesB.threshold run gen reuse policy mat path parent mal nm allowed head.classifies children)
    intro _ _ _ _ _ _ _ _ hm forced
    cases hm; contradiction
termination_by sizeOf f

/-- Every true competing execution consumes the generated satisfaction
prefix and preserves the caller's suffix and alternate stack. -/
theorem typed_competing_recovery {t f args other} {s : Spend t f} (run : Run s)
    (gen : satisfyFinal f s.env = some args) (reuse : Reuse s args other)
    (policy : StandardCanonical s other) (mat : CompetingMaterial s other) : Recovers s other f false := by
  have rows := typedEvidence run gen reuse policy mat s.compiled.typed s.compiled.allowed .here
  rw [s.compiled.topLevel] at rows
  change BranchEvidence s other f .B at rows
  intro expected sel xs alt out bs seen ok rest final
  obtain ⟨top, rfl, truth⟩ := final
  obtain ⟨w, tail, value, input, shape, rfl, row⟩ := rows seen (by simpa [branchSuffix] using ok)
  obtain ⟨rfl,rfl⟩ := List.cons.inj shape
  change RowEvidence _ _ _ (castToBool top) _ at row
  rw [truth] at row
  exact ⟨row.agrees sel (by simp) ▸ input, rfl⟩

/-- For a fixed legacy P2SH redeem script, every accepted, independently
framed standard competitor satisfying Reuse has the generated scriptSig. -/
theorem p2shStandardCanonicalNonMalleability : Obligation .whole .p2sh .standardCanonicalNonMalleability := by
  intro f _ s run key
  exact p2sh_unique_of_competing_recovery s run key (fun gen reuse policy mat =>
    typed_competing_recovery run gen reuse policy mat)

end LeanMiniscript.Miniscript.Legacy
