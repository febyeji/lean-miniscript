import LeanMiniscript.Miniscript.MalleabilitySatisfactionProofs
import LeanMiniscript.Miniscript.SatisfactionPossibilityProofs
import LeanMiniscript.Miniscript.Sane

/-!
# Final satisfaction availability

For a fragment with the BIP379 `m` modifier, every possible satisfaction is
usable. If it also has `e`, it has an unsigned usable dissatisfaction. Proving
these together lets a parent select one branch and canonically dissatisfy
its siblings. Static sanity also supplies `s`, so the selected satisfaction
passes the final signature check.
-/

namespace LeanMiniscript.Miniscript
open LeanMiniscript.Script

private def UsableWhenPossible : CandidateResult → Prop
  | .impossible => True
  | .candidate c => c.status = .usable

private def UnsignedUsable (r : CandidateResult) : Prop :=
  ∃ c, r = .candidate c ∧ c.hasSig = false ∧ c.status = .usable

private theorem UnsignedUsable.usable {r} (h : UnsignedUsable r) : UsableWhenPossible r := by
  obtain ⟨c, rfl, _, ok⟩ := h
  exact ok

private theorem UnsignedUsable.possible {r} (h : UnsignedUsable r) : r.Possible := by
  obtain ⟨c, rfl, _⟩ := h
  simp

private theorem unsigned_witness (w : Witness) : UnsignedUsable (.usable w false) := ⟨_, rfl, rfl, rfl⟩

private theorem UsableWhenPossible.combine {a b} (ha : UsableWhenPossible a) (hb : UsableWhenPossible b) : UsableWhenPossible (a.combine b) := by
  cases a <;> cases b <;> first
    | trivial
    | exact (SatisfactionCandidate.combine_status_eq_usable_iff ..).mpr ⟨ha, hb⟩

private theorem UnsignedUsable.combine {a b} (ha : UnsignedUsable a) (hb : UnsignedUsable b) : UnsignedUsable (a.combine b) := by
  obtain ⟨x, rfl, hx, ux⟩ := ha
  obtain ⟨y, rfl, hy, uy⟩ := hb
  exact ⟨_, rfl, by simp [hx, hy], (SatisfactionCandidate.combine_status_eq_usable_iff ..).mpr ⟨ux, uy⟩⟩

private theorem UsableWhenPossible.select {a b} (ha : UsableWhenPossible a) (hb : UsableWhenPossible b)
    (signed : a.Signed ∨ b.Signed) : UsableWhenPossible (a.select b) := by
  cases a with
  | impossible => exact hb
  | candidate x =>
    cases b with
    | impossible => exact ha
    | candidate y =>
      change x.status = _ at ha
      change y.status = _ at hb
      change (x.select y).status = _
      rcases signed with sx | sy
      · have hx := sx x rfl
        cases hy : y.hasSig <;> simp [SatisfactionCandidate.select, hx, hy, ha, hb]
        change (if x.cost ≤ y.cost then x else y).status = _
        split <;> assumption
      · have hy := sy y rfl
        cases hx : x.hasSig <;> simp [SatisfactionCandidate.select, hx, hy, ha, hb]
        change (if x.cost ≤ y.cost then x else y).status = _
        split <;> assumption

private theorem UnsignedUsable.select_left {a b} (ha : UnsignedUsable a) (sb : b.Signed) : UnsignedUsable (a.select b) := by
  obtain ⟨x, rfl, hx, ux⟩ := ha
  cases b with
  | impossible => exact ⟨_, rfl, hx, ux⟩
  | candidate y => exact ⟨x, by simp [CandidateResult.select, SatisfactionCandidate.select, hx, sb y rfl], hx, ux⟩

private theorem UnsignedUsable.select_right {a b : CandidateResult} (sa : a.Signed) (hb : UnsignedUsable b) : UnsignedUsable (a.select b) := by
  obtain ⟨y, rfl, hy, uy⟩ := hb
  cases a with
  | impossible => exact ⟨_, rfl, hy, uy⟩
  | candidate x => exact ⟨y, by simp [CandidateResult.select, SatisfactionCandidate.select, hy, sa x rfl], hy, uy⟩

private theorem UsableWhenPossible.extra {a b : CandidateResult} (ha : UsableWhenPossible a) (sb : b.Signed)
    (present : b.Possible → a.Possible) : UsableWhenPossible (a.select b.markOvercomplete) := by
  cases b with
  | impossible => cases a <;> exact ha
  | candidate y =>
    cases a with
    | impossible => exact False.elim ((present (by simp)) rfl)
    | candidate x =>
      change x.status = _ at ha
      change (x.select y.markOvercomplete).status = _
      cases hx : x.hasSig <;> simp [SatisfactionCandidate.select, hx, ha, sb y rfl]

private theorem UnsignedUsable.selector {r} (h : UnsignedUsable r) (v) : UnsignedUsable (r.withSelector v) := by
  obtain ⟨c, rfl, unsigned, ok⟩ := h
  exact ⟨_, rfl, unsigned, ok⟩

private theorem UsableWhenPossible.selector {r} (h : UsableWhenPossible r) (v) : UsableWhenPossible (r.withSelector v) := by
  cases r <;> exact h

open CandidatePair

private def unsignedIndices (rows : List (CandidatePair × Nat)) :=
  (rows.filter (fun row => row.1.unsignedSat)).map Prod.snd

private def signedIndices (rows : List (CandidatePair × Nat)) :=
  rows.filterMap fun (child, i) => match child.sat with
    | .candidate sat => if sat.hasSig then some (i, thresholdWeight sat child.dsat) else none
    | .impossible => none

private def possibleIndices (rows : List (CandidatePair × Nat)) :=
  (rows.filter (fun row => row.1.sat.isPossible)).map Prod.snd

/-- Partition satisfiable children by signature presence before the cost sort. -/
private theorem partition_indices (rows : List (CandidatePair × Nat)) :
    (unsignedIndices rows ++ (signedIndices rows).map Prod.fst).Perm (possibleIndices rows) := by
  induction rows with
  | nil => exact .nil
  | cons row rows ih =>
    rcases row with ⟨⟨sat, dsat⟩, i⟩
    cases sat with
    | impossible => exact ih
    | candidate c =>
      cases sig : c.hasSig <;> simp [unsignedIndices, signedIndices, possibleIndices, unsignedSat,
        CandidateResult.isPossible, sig] at ⊢
      · exact ih
      · exact List.perm_middle.trans (ih.cons _)

private theorem possible_length (pairs : List CandidatePair) (offset : Nat) :
    (possibleIndices (pairs.zipIdx offset)).length = satCount pairs := by
  induction pairs generalizing offset with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [List.zipIdx_cons, possibleIndices, List.filter_cons, satCount]
    split <;> simp_all [possibleIndices] <;> omega

/-- Each unsigned choice uses one child without the static signed guarantee. -/
private theorem unsigned_bound {pairs flags} (security : SignatureSecurityList pairs flags)
    (offset : Nat) : (unsignedIndices (pairs.zipIdx offset)).length ≤ countUnsigned flags := by
  induction security generalizing offset with
  | nil => exact Nat.le_refl _
  | @cons pair signed pairs signs head tail ih =>
    have bound := ih (offset + 1)
    simp only [unsignedIndices, List.zipIdx_cons, List.filter_cons, List.length_map] at bound ⊢
    cases signed
    · split <;> simp only [countUnsigned, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    · have : pair.unsignedSat = false := by
        cases hs : pair.sat with
        | impossible => simp [unsignedSat, hs]
        | candidate c => simp [unsignedSat, hs, head.satSigned rfl c hs]
      simpa [this, countUnsigned] using bound

private theorem positions_available {pairs flags} (security : SignatureSecurityList pairs flags)
    {k : Nat} (limit : countUnsigned flags ≤ k) (enough : k ≤ satCount pairs) :
    ∃ positions, thresholdPositions k pairs = some positions ∧ positions.length = k ∧
      positions.Nodup ∧ ∀ i ∈ positions, ∃ child, pairs[i]? = some child ∧ child.sat.Possible := by
  let rows := pairs.zipIdx
  let unsigned := unsignedIndices rows
  let signed := signedIndices rows
  have perm := partition_indices rows
  have bound : unsigned.length ≤ k := Nat.le_trans (unsigned_bound security 0) limit
  have total : unsigned.length + signed.length = satCount pairs := by
    simpa [rows, unsigned, signed, possible_length] using perm.length_eq
  let sorted := signed.mergeSort fun a b => a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)
  let chosen := unsigned ++ (sorted.take (k - unsigned.length)).map Prod.fst
  have selected : thresholdPositions k pairs = some chosen := by
    unfold thresholdPositions
    change (if unsigned.length ≤ k ∧ k - unsigned.length ≤ signed.length then some chosen else none) = _
    rw [if_pos ⟨bound, by omega⟩]
  have reordered : (unsigned ++ sorted.map Prod.fst).Perm (possibleIndices rows) :=
    ((List.mergeSort_perm ..).map Prod.fst |>.append_left unsigned).trans perm
  have sub : chosen.Sublist (unsigned ++ sorted.map Prod.fst) :=
    ((List.take_sublist ..).map Prod.fst).append_left _
  have nd : (possibleIndices rows).Nodup := by
    apply ((List.filter_sublist ..).map Prod.snd).nodup
    change (pairs.zipIdx.map Prod.snd).Nodup
    rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  refine ⟨chosen, selected, (thresholdPositions_spec selected).1, sub.nodup (reordered.symm.nodup nd), ?_⟩
  intro i mem
  obtain ⟨⟨child, j⟩, row, rfl⟩ := List.mem_map.mp (reordered.subset (sub.subset mem))
  obtain ⟨member, possible⟩ := List.mem_filter.mp row
  exact ⟨child, List.mk_mem_zipIdx_iff_getElem?.mp member, (CandidateResult.isPossible_eq_true_iff _).mp possible⟩

private theorem count_before (indices : List Nat) (unique : indices.Nodup) (n : Nat) :
    indices.countP (· < n + 1) = indices.countP (· < n) + (if n ∈ indices then 1 else 0) := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp unique
    have prev := ih nd
    by_cases eq : n = i
    · subst i
      simp [fresh, prev]
    · by_cases lt : i < n
      · have lt' : i < n + 1 := by omega
        simp [lt, lt', prev, eq] <;> omega
      · have ge : ¬ i < n + 1 := by omega
        simp [lt, ge, prev, eq]

/-- At each reverse traversal step the remaining quota counts selected indices
in the unvisited prefix. -/
private theorem assembled_available (indices : List Nat) (unique : indices.Nodup)
    (pairs : List CandidatePair) (ready : ∀ p ∈ pairs, UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat)
    (chosen : ∀ i p, pairs[i]? = some p → i ∈ indices → p.sat.Possible) :
    let result := assembleThreshold indices pairs.length (indices.countP (· < pairs.length)) pairs.reverse
    UsableWhenPossible result ∧ result.Possible := by
  induction pairs using List.snocInduction with
  | nil => simp [assembleThreshold, UsableWhenPossible, CandidateResult.usable]
  | snoc prior child ih =>
    have prefixReady : ∀ p ∈ prior, UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat := fun p h => ready p (by simp [h])
    have prefixChosen : ∀ i p, prior[i]? = some p → i ∈ indices → p.sat.Possible := by
      intro i p found
      apply chosen
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).choose]
    have ⟨u, possible⟩ := ih prefixReady prefixChosen
    have ⟨sat, dsat⟩ := ready child (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, count_before indices unique, assembleThreshold, Nat.add_sub_cancel]
    by_cases included : prior.length ∈ indices
    · simp only [included, if_true]
      have available := chosen prior.length child (by simp) included
      exact ⟨u.combine sat, possible.combine available⟩
    · simp only [included, if_false, Nat.add_zero]
      exact ⟨u.combine dsat.usable, possible.combine dsat.possible⟩

private theorem threshold_usable {pairs flags} (security : SignatureSecurityList pairs flags)
    (k : Nat) (limit : countUnsigned flags ≤ k)
    (ready : ∀ p ∈ pairs, UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat) :
    UsableWhenPossible (thresholdSatisfaction k pairs) := by
  by_cases possible : (thresholdSatisfaction k pairs).Possible
  · obtain ⟨indices, positions, length, nd, chosen⟩ := positions_available security limit
      ((thresholdSatisfaction_possible_iff _ _ fun p h => (ready p h).2.possible).mp possible)
    have enough : indices.countP (· < pairs.length) = k := by
      rw [← length, List.countP_eq_length]
      intro i hi
      obtain ⟨_, found, _⟩ := chosen i hi
      exact decide_eq_true (List.getElem?_eq_some_iff.mp found).choose
    have ⟨usable, existsResult⟩ := assembled_available indices nd pairs ready (by
      intro i p h hi
      obtain ⟨q, read, sat⟩ := chosen i hi
      cases Option.some.inj (h.symm.trans read)
      exact sat)
    rw [enough] at usable existsResult
    simp only [thresholdSatisfaction, thresholdSatisfactionFromCounts, positions]
    split
    · rename_i eq
      rwa [← eq]
    · contradiction
  · have impossible : thresholdSatisfaction k pairs = .impossible := Classical.not_not.mp possible
    rw [impossible]; trivial

/-- In an all-signed table the zero row is freely available. Every possible
positive row is signed and usable. This also covers both multisig encodings. -/
private theorem signed_rows (pairs : List CandidatePair)
    (ready : ∀ p ∈ pairs, UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat ∧ p.sat.Signed) :
    UnsignedUsable (selectExactly 0 pairs) ∧ ∀ j,
      UsableWhenPossible (selectExactly (j + 1) pairs) ∧ (selectExactly (j + 1) pairs).Signed := by
  induction pairs using List.snocInduction with
  | nil =>
    refine ⟨unsigned_witness [], fun _ => ⟨True.intro, CandidateResult.signed_impossible⟩⟩
  | snoc prior p ih =>
    obtain ⟨zero, positives⟩ := ih fun q h => ready q (by simp [h])
    obtain ⟨sat, dsat, signed⟩ := ready p (by simp)
    constructor
    · rw [selectExactly_append, extendCounts_getD_zero]
      exact zero.combine dsat
    · intro j
      rw [selectExactly_append, extendCounts_getD_succ]
      have prev : UsableWhenPossible (selectExactly j prior) := by
        cases j <;> first | exact zero.usable | exact (positives _).1
      have ⟨current, secure⟩ := positives j
      exact ⟨(current.combine dsat.usable).select (prev.combine sat) (.inr signed.combine_right),
        secure.combine_left.select signed.combine_right⟩

private theorem threshold_free (pairs : List CandidatePair) (k : Nat)
    (ready : ∀ p ∈ pairs, UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat ∧ p.sat.Signed) :
    UnsignedUsable (thresholdDissatisfaction k (countCandidates pairs)) := by
  obtain ⟨zero, positives⟩ := signed_rows pairs ready
  cases table : countCandidates pairs with
  | nil => simp [selectExactly, table, List.getD, UnsignedUsable] at zero
  | cons first rest =>
    have start : UnsignedUsable first := by simpa [selectExactly, table] using zero
    apply List.foldlRecOn (motive := UnsignedUsable) _ _ start
    intro acc ok row mem
    split
    · exact ok
    · obtain ⟨r, i⟩ := row
      have signed : r.Signed := by
        obtain ⟨_, found⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp mem
        have secured := (positives (i - 1)).2
        simpa [selectExactly, table, List.getD_eq_getElem?_getD, found] using secured
      exact ok.select_left signed.markOvercomplete

private theorem key_rows (keys : List PubKey) (env : SatEnv) (w : Witness) (k : Nat) :
    UsableWhenPossible (selectExactly k (keys.map fun key =>
      { sat := (env.signatureFor key).elim .impossible fun sig => .usable [sig] true
        dsat := .usable w false })) := by
  have ready (p) (member : p ∈ keys.map (fun key =>
      { sat := (env.signatureFor key).elim .impossible fun sig => .usable [sig] true
        dsat := .usable w false : CandidatePair })) :
      UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat ∧ p.sat.Signed := by
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    cases sig : env.signatureFor key with
    | none => exact ⟨True.intro, unsigned_witness _, CandidateResult.signed_impossible⟩
    | some s => exact ⟨rfl, unsigned_witness _, CandidateResult.signed_usable [s]⟩
  obtain ⟨zero, positives⟩ := signed_rows _ ready
  cases k with
  | zero => exact zero.usable
  | succ j => exact (positives j).1

private theorem legacy_key_rows (keys : List PubKey) (env : SatEnv) (k : Nat) :
    UsableWhenPossible (finalizeLegacyMulti (selectExactly k (keys.map (legacyMultiKeyChoice · env)))) := by
  have eqs (key) : legacyMultiKeyChoice key env =
      { sat := (env.signatureFor key).elim .impossible fun s => .usable [s] true
        dsat := .usable [] false } := by cases h : env.signatureFor key <;> simp [legacyMultiKeyChoice, h]
  simp only [eqs]
  have ok := key_rows keys env [] k
  cases sel : selectExactly k _ <;> rw [sel] at ok <;> exact ok

private theorem additive_key_rows (keys : List PubKey) (env : SatEnv) (k : Nat) :
    UsableWhenPossible (selectExactly k (keys.map (multiAKeyChoice · env))) := by
  have eqs (key) : multiAKeyChoice key env =
      { sat := (env.signatureFor key).elim .impossible fun s => .usable [s] true
        dsat := .usable [falseElement] false } := by cases h : env.signatureFor key <;> simp [multiAKeyChoice, h]
  simp only [eqs]
  exact key_rows keys env [falseElement] k

private theorem and_of_bool {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by simpa using h
private theorem or_of_bool {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by simpa using h

mutual
private theorem fragment_available {ctx fragment ty mods} (env : SatEnv)
    (arity : fragment.CandidateArity) (typed : HasType ctx fragment ty)
    (mal : HasMalleability ctx fragment mods) (nm : mods.nonMalleable = true) :
    UsableWhenPossible (satisfactionCandidates fragment env).sat ∧
      (mods.e = true → UnsignedUsable (satisfactionCandidates fragment env).dsat) := by
  cases typed with
  | zero => cases mal; exact ⟨True.intro, fun _ => unsigned_witness _⟩
  | one => cases mal; exact ⟨rfl, by simp⟩
  | pk_k key | pk_h key =>
    cases mal
    refine ⟨?_, fun _ => unsigned_witness _⟩
    cases h : env.signatureFor key <;> simp [satisfactionCandidates, keyCandidates, h, UsableWhenPossible, CandidateResult.usable]
  | older n | after n =>
    cases mal
    refine ⟨?_, by simp⟩
    simp only [satisfactionCandidates]
    split <;> first | rfl | trivial
  | sha256 h | hash256 h | ripemd160 h | hash160 h =>
    cases mal
    refine ⟨?_, by simp⟩
    simp only [satisfactionCandidates, hashCandidates]
    split <;> first | rfl | trivial
  | and_v tx ty _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal with
    | and_v mx my =>
      obtain ⟨nx, ny⟩ := and_of_bool nm
      exact ⟨(fragment_available env arity.1 tx mx nx).1.combine
        (fragment_available env arity.2 ty my ny).1, by simp⟩
  | and_b tx ty =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal with
    | and_b mx my =>
      obtain ⟨nx, ny⟩ := and_of_bool nm
      obtain ⟨ux, dx⟩ := fragment_available env arity.1 tx mx nx
      obtain ⟨uy, dy⟩ := fragment_available env arity.2 ty my ny
      refine ⟨ux.combine uy, fun e => ?_⟩
      obtain ⟨ex, ey, sx, sy⟩ := (boolAnd4_eq_true ..).mp e
      have xs := (candidateModifiers_of_arity env arity.1 tx mx).signedSat sx
      have ys := (candidateModifiers_of_arity env arity.2 ty my).signedSat sy
      exact (((dx ex).combine (dy ey)).select_left ys.combine_right.markOvercomplete).select_left
        xs.combine_left.markOvercomplete
  | or_b tx _ ty _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal with
    | or_b mx my =>
      obtain ⟨nx, ny, ex, ey, choice⟩ := (boolAnd5_eq_true ..).mp nm
      obtain ⟨ux, dx⟩ := fragment_available env arity.1 tx mx nx
      obtain ⟨uy, dy⟩ := fragment_available env arity.2 ty my ny
      have fx := dx ex
      have fy := dy ey
      refine ⟨?_, fun _ => fx.combine fy⟩
      apply UsableWhenPossible.extra
      · apply (ux.combine fy.usable).select (fx.usable.combine uy)
        rcases or_of_bool choice with sx | sy
        · exact .inl ((candidateModifiers_of_arity env arity.1 tx mx).signedSat sx).combine_left
        · exact .inr ((candidateModifiers_of_arity env arity.2 ty my).signedSat sy).combine_right
      · rcases or_of_bool choice with sx | sy
        · exact ((candidateModifiers_of_arity env arity.1 tx mx).signedSat sx).combine_left
        · exact ((candidateModifiers_of_arity env arity.2 ty my).signedSat sy).combine_right
      · intro both
        exact (CandidateResult.select_possible_iff ..).mpr (.inl
          (((CandidateResult.combine_possible_iff ..).mp both).1.combine fy.possible))
  | or_c tx _ _ ty | or_d tx _ _ ty =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal
    rename_i mx my
    obtain ⟨nx, ny, ex, choice⟩ := (boolAnd4_eq_true ..).mp nm
    obtain ⟨ux, dx⟩ := fragment_available env arity.1 tx mx nx
    obtain ⟨uy, dy⟩ := fragment_available env arity.2 ty my ny
    refine ⟨ux.select ((dx ex).usable.combine uy) ?_, ?_⟩
    · rcases or_of_bool choice with sx | sy
      · exact .inl ((candidateModifiers_of_arity env arity.1 tx mx).signedSat sx)
      · exact .inr ((candidateModifiers_of_arity env arity.2 ty my).signedSat sy).combine_right
    · first | exact fun e => (dx ex).combine (dy e) | simp
  | or_i tx ty _ _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal with
    | or_i mx my =>
      obtain ⟨nx, ny, choice⟩ := (boolAnd3_eq_true ..).mp nm
      obtain ⟨ux, dx⟩ := fragment_available env arity.1 tx mx nx
      obtain ⟨uy, dy⟩ := fragment_available env arity.2 ty my ny
      have cx := candidateModifiers_of_arity env arity.1 tx mx
      have cy := candidateModifiers_of_arity env arity.2 ty my
      refine ⟨(ux.selector _).select (uy.selector _) ?_, fun e => ?_⟩
      · rcases or_of_bool choice with sx | sy
        · exact .inl ((cx.signedSat sx).withSelector _)
        · exact .inr ((cy.signedSat sy).withSelector _)
      · rcases or_of_bool e with left | right
        · obtain ⟨ex, fy⟩ := and_of_bool left
          exact ((dx ex).selector _).select_left ((cy.forcedDsat fy).withSelector _)
        · obtain ⟨ey, fx⟩ := and_of_bool right
          exact UnsignedUsable.select_right ((cx.forcedDsat fx).withSelector _) ((dy ey).selector _)
  | andor tx _ _ ty tz _ _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal with
    | andor mx my mz =>
      obtain ⟨nx, ny, nz, ex, choice⟩ := (boolAnd5_eq_true ..).mp nm
      obtain ⟨ux, dx⟩ := fragment_available env arity.1 tx mx nx
      obtain ⟨uy, _⟩ := fragment_available env arity.2.1 ty my ny
      obtain ⟨uz, dz⟩ := fragment_available env arity.2.2 tz mz nz
      have cx := candidateModifiers_of_arity env arity.1 tx mx
      have cy := candidateModifiers_of_arity env arity.2.1 ty my
      have cz := candidateModifiers_of_arity env arity.2.2 tz mz
      refine ⟨(ux.combine uy).select ((dx ex).usable.combine uz) ?_, fun e => ?_⟩
      · rcases or_of_bool choice with xy | sz
        · rcases or_of_bool xy with sx | sy
          · exact .inl (cx.signedSat sx).combine_left
          · exact .inl (cy.signedSat sy).combine_right
        · exact .inr (cz.signedSat sz).combine_right
      · obtain ⟨ez, other⟩ := and_of_bool e
        apply ((dx ex).combine (dz ez)).select_left
        rcases or_of_bool other with sx | fy
        · exact (cx.signedSat sx).combine_left.markNonCanonical
        · exact (cy.forcedDsat fy).combine_right.markNonCanonical
  | @a_wrap x _ t | @c_wrap x _ t | @n_wrap x _ t | @s_wrap x _ t _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal; rename_i m
    have child := fragment_available (fragment := x) env arity t m nm
    exact child
  | @v_wrap x _ t =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal; rename_i m
    exact ⟨(fragment_available (fragment := x) env arity t m nm).1, by simp⟩
  | @d_wrap x _ t _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal; rename_i m
    exact ⟨(fragment_available (fragment := x) env arity t m nm).1.selector _, fun _ => unsigned_witness _⟩
  | @j_wrap x _ t _ =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal; rename_i m
    refine ⟨(fragment_available (fragment := x) env arity t m nm).1, fun e => ?_⟩
    exact (unsigned_witness _).select_left
      ((candidateModifiers_of_arity (fragment := x) env arity t m).forcedDsat e).requireNonemptyRuntimeTop.markNonCanonical
  | @thresh k x xs modsX types tx dx ux ts shape pos bound =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal with
    | @thresh _ _ modifiers ms =>
      obtain ⟨allM, allE, limit⟩ := (boolAnd3_eq_true ..).mp nm
      have ts' := HasTypeList.cons tx ts
      have ready := children_available env arity.2 ts' ms allM allE
      have security := (candidateModifiersList_of_arity env arity.2 ts' ms).signatureSecurity
      have valid : candidateThresholdValid k (x :: xs).length :=
        ⟨by omega, bound, ArithmeticScriptNatSafe.of_lt (by
          simpa [MAX_BIP_ARITHMETIC_VALUE, MAX_BIP_LOCK_VALUE, maxArithmeticScriptNatExclusive] using arity.1)⟩
      simp only [satisfactionCandidates, valid, ↓reduceIte]
      exact ⟨threshold_usable security _ (by simpa [MalleabilityModifiers.atMostNonS] using limit)
        (fun p h => ⟨(ready p h).1, (ready p h).2.1⟩),
        fun e => threshold_free _ _ (fun p h => ⟨(ready p h).1, (ready p h).2.1, (ready p h).2.2 e⟩)⟩
  | multi k keys pos bound =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal
    have size : keys.length ≤ maxPubKeysPerMultiSig := arity
    have guard : ¬ (k = 0 ∨ keys.length < k ∨ maxPubKeysPerMultiSig < keys.length) := by omega
    simp only [satisfactionCandidates, legacyMultiCandidates, guard, ↓reduceIte]
    exact ⟨legacy_key_rows .., fun _ => unsigned_witness _⟩
  | multi_a k keys pos bound =>
    simp only [CoreFragment.CandidateArity] at arity
    cases mal
    have size : keys.length ≤ MAX_PUBKEYS_PER_MULTI_A := arity
    have valid : candidateThresholdValid k keys.length :=
      ⟨by omega, bound, ArithmeticScriptNatSafe.of_lt (by change k < 2147483648; simp [MAX_PUBKEYS_PER_MULTI_A] at size; omega)⟩
    simp only [satisfactionCandidates, multiACandidates, valid, ↓reduceIte]
    exact ⟨additive_key_rows .., fun _ => unsigned_witness _⟩

private theorem children_available {ctx fs ts mods} (env : SatEnv) (arity : ∀ f ∈ fs, f.CandidateArity)
    (typed : HasTypeList ctx fs ts) (mal : HasMalleabilityList ctx fs mods)
    (nm : MalleabilityModifiers.allNonMalleable mods = true) (e : MalleabilityModifiers.allE mods = true) :
    ∀ p ∈ satisfactionCandidatesList fs env, UsableWhenPossible p.sat ∧ UnsignedUsable p.dsat ∧
      (MalleabilityModifiers.allS mods = true → p.sat.Signed) := by
  cases typed with
  | nil => cases mal; simp
  | cons t ts =>
    cases mal with
    | cons m ms =>
      obtain ⟨nx, ns⟩ := and_of_bool nm
      obtain ⟨ex, es⟩ := and_of_bool e
      intro p member
      rcases List.mem_cons.mp member with rfl | h
      · obtain ⟨sat, dsat⟩ := fragment_available env (arity _ (.head _)) t m nx
        exact ⟨sat, dsat ex, fun s => (candidateModifiers_of_arity env (arity _ (.head _)) t m).signedSat (and_of_bool s).1⟩
      · obtain ⟨sat, dsat, signed⟩ := children_available env (fun f m => arity f (.tail _ m)) ts ms ns es p h
        exact ⟨sat, dsat, fun s => signed (and_of_bool s).2⟩
end

/-- A structurally possible satisfaction survives both the DONTUSE and HASSIG
filters under the indicated malleability modifiers. -/
theorem finalWitness_of_possible_arity {ctx f ty mods} (env : SatEnv) (arity : CoreFragment.CandidateArity f)
    (typed : HasType ctx f ty) (mal : HasMalleability ctx f mods) (nm : mods.nonMalleable = true)
    (signs : mods.s = true) (possible : (satisfactionCandidates f env).sat.Possible) :
    ∃ witness, satisfyFinal f env = some witness := by
  have usable := (fragment_available env arity typed mal nm).1
  have signed := (candidateModifiers_of_arity env arity typed mal).signedSat signs
  cases h : (satisfactionCandidates f env).sat with
  | impossible => exact (possible h).elim
  | candidate c =>
    exact ⟨c.witness, (CandidateResult.finalWitness?_eq_some_iff ..).mpr
      ⟨c, h, by simpa only [h, UsableWhenPossible] using usable, signed c h, rfl⟩⟩

/-- An expressive, nonmalleable fragment has an unsigned usable dissatisfaction. -/
theorem dissatisfaction_of_expressive_arity {ctx f ty mods} (env : SatEnv) (arity : CoreFragment.CandidateArity f)
    (typed : HasType ctx f ty) (mal : HasMalleability ctx f mods) (nm : mods.nonMalleable = true)
    (expressive : mods.e = true) : ∃ witness, dissatisfy f env = some witness := by
  obtain ⟨c, hc, _, usable⟩ := (fragment_available env arity typed mal nm).2 expressive
  exact ⟨c.witness, by simp [dissatisfy, hc, CandidateResult.usableWitness?, usable]⟩

/-- Static sanity ensures a possible satisfaction survives the BIP379
DONTUSE and HASSIG filters. -/
theorem SaneFragment.satisfyFinal_of_possible {ctx} (sane : SaneFragment ctx) (env : SatEnv)
    (possible : (satisfactionCandidates sane.checked.fragment env).sat.Possible) :
    ∃ witness, satisfyFinal sane.checked.fragment env = some witness :=
  finalWitness_of_possible_arity env (sane.checked.fragment.candidateArity_of_wellFormed sane.checked.wellFormed)
    sane.checked.hasType sane.hasMalleability sane.nonMalleable sane.needsSignature possible

end LeanMiniscript.Miniscript
