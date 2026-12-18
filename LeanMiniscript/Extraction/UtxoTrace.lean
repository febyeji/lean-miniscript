import LeanMiniscript.Extraction.UtxoOrder

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin

/-- Flags and wire-order witnesses travel with the transaction. -/
structure Request where
  tx : Transaction
  flags : CoreVerificationFlags
  witness : Fin tx.inputs.size → List ByteArray

structure Observation where
  request : Request
  spent : Array TxOutput
  results : Array (Except TransactionVerificationError Unit)

def observe (r : Request) (spent : Array TxOutput) : Observation :=
  ⟨r, spent, Array.ofFn fun i : Fin r.tx.inputs.size =>
    verifyTransactionInput r.flags r.tx spent i.val (r.witness i)⟩

/-- Resolve inputs against the pre-step view. A verifier error is recorded
in the trace and does not stop the checked UTXO traversal. -/
def run (u : View) : List Request → Option (View × List Observation)
  | [] => some (u, [])
  | r :: rs => do
    let v ← step u r.tx
    let spent ← prevouts u r.tx
    let (final, trace) ← run v rs
    return (final, observe r spent :: trace)

/-- Swap positions i and i+1 only when both exist and their touched keys
are disjoint. The same positions can be replayed on the recorded trace. -/
def swapAt {α : Type} (tx : α → Transaction) : Nat → List α → Option (List α)
  | 0, a :: b :: xs =>
    if Independent (tx a) (tx b) then some (b :: a :: xs) else none
  | i + 1, a :: xs => (swapAt tx i xs).map (a :: ·)
  | _, _ => none

def reorder {α : Type} (tx : α → Transaction) (moves : List Nat) (xs : List α) :=
  moves.foldlM (fun ys i => swapAt tx i ys) xs

variable {u final : View} {r : Request} {rs rs' : List Request} {trace : List Observation}

theorem observe_result {spent : Array TxOutput} (hp : prevouts u r.tx = some spent)
    (i : Fin r.tx.inputs.size) :
    (observe r spent).results[i.val]? = verifyAt u r.tx r.flags i (r.witness i) := by
  simp [observe, verifyAt, hp, i.isLt]

theorem run_cons :
    run u (r :: rs) = some (final, trace) ↔
      Ready u r.tx ∧ ∃ spent tail, prevouts u r.tx = some spent ∧
        run (update u r.tx) rs = some (final, tail) ∧ trace = observe r spent :: tail := by
  by_cases h : Ready u r.tx
  · simp [run, step, h, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨spent, hp, _, tail, ht, rfl, rfl⟩
      exact ⟨spent, hp, tail, ht, rfl⟩
    · rintro ⟨spent, hp, tail, ht, rfl⟩
      exact ⟨spent, hp, _, tail, ht, rfl, rfl⟩
  · simp [run, step, h]

private theorem ready_before {a b : Transaction}
    (ha : Ready (update u b) a) (h : Independent a b) : Ready u a := by
  refine ⟨ha.1, ?_, ?_⟩
  · intro key hk
    rw [← update_untouched (u := u) (h key (List.mem_append_left _ hk))]
    exact ha.2.1 key hk
  · intro key hk
    rw [← update_untouched (u := u) (h key (List.mem_append_right _ hk))]
    exact ha.2.2 key hk

private theorem run_swap_head {a b : Request} (h : Independent a.tx b.tx)
    (exec : run u (a :: b :: rs) = some (final, trace)) :
    ∃ trace', swapAt (fun o : Observation => o.request.tx) 0 trace = some trace' ∧
      run u (b :: a :: rs) = some (final, trace') := by
  obtain ⟨ha, sa, _, pa, rest, rfl⟩ := run_cons.mp exec
  obtain ⟨hb, sb, tail, pb, suffix, rfl⟩ := run_cons.mp rest
  have hb₀ := ready_before hb h.symm
  obtain ⟨_, beforeA, afterA, _⟩ := prevouts_preserved ha h
  obtain ⟨_, beforeB, afterB, _⟩ := prevouts_preserved hb₀ h.symm
  cases Option.some.inj (beforeA.symm.trans pa)
  cases Option.some.inj (afterB.symm.trans pb)
  rw [show update (update u a.tx) b.tx = update (update u b.tx) a.tx from
    funext (update_commute h)] at suffix
  refine ⟨_, ?_, run_cons.mpr ⟨hb₀, _, _, beforeB, run_cons.mpr
    ⟨ready_after ha h, _, _, afterA, suffix, rfl⟩, rfl⟩⟩
  simp [swapAt, observe, h]

private theorem run_swap {i : Nat} (move : swapAt Request.tx i rs = some rs')
    (exec : run u rs = some (final, trace)) :
    ∃ trace', swapAt (fun o : Observation => o.request.tx) i trace = some trace' ∧
      run u rs' = some (final, trace') := by
  induction i generalizing rs rs' u trace with
  | zero =>
    match rs with
    | [] | [_] => simp [swapAt] at move
    | a :: b :: rest =>
      simp only [swapAt] at move
      split at move
      · cases move
        exact run_swap_head ‹Independent a.tx b.tx› exec
      · contradiction
  | succ i ih =>
    cases rs with
    | nil => simp [swapAt] at move
    | cons r rest =>
      obtain ⟨tail', hm, rfl⟩ := Option.map_eq_some_iff.mp (by rwa [swapAt] at move)
      obtain ⟨hr, spent, _, hp, ht, rfl⟩ := run_cons.mp exec
      obtain ⟨obs, hs, he⟩ := ih hm ht
      exact ⟨_, by simp [swapAt, hs], run_cons.mpr ⟨hr, spent, obs, hp, he, rfl⟩⟩

/-- Any finite sequence of checked adjacent swaps preserves the final view
and moves entire observations by the very same sequence of positions.
Only the original execution is assumed to succeed. -/
theorem run_reorder {moves : List Nat}
    (exec : run u rs = some (final, trace))
    (movesOk : reorder Request.tx moves rs = some rs') :
    ∃ trace', reorder (fun o : Observation => o.request.tx) moves trace = some trace' ∧
      run u rs' = some (final, trace') := by
  induction moves generalizing rs trace with
  | nil =>
    simp [reorder] at movesOk
    subst rs'
    exact ⟨trace, rfl, exec⟩
  | cons i moves ih =>
    simp [reorder, Option.bind_eq_some_iff] at movesOk
    obtain ⟨mid, hm, more⟩ := movesOk
    obtain ⟨obs, hs, he⟩ := run_swap hm exec
    obtain ⟨trace', rest, done⟩ := ih he more
    exact ⟨trace', by simpa [reorder, hs] using rest, done⟩

end LeanMiniscript.Extraction.Utxo
