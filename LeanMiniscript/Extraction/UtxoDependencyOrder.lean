import LeanMiniscript.Extraction.UtxoTrace

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin

/-- Tags are positions in the original list. Only inversions need a disjointness check.
The permutation check makes both lookups in each pair total. -/
def DependencyOrder (txs : List Transaction) (order : List Nat) : Prop :=
  order.Perm (List.range txs.length) ∧
    order.Pairwise fun i j => i < j ∨ ∀ a ∈ txs[i]?, ∀ b ∈ txs[j]?, Independent b a

instance (txs : List Transaction) (order : List Nat) : Decidable (DependencyOrder txs order) := by
  unfold DependencyOrder
  infer_instance

/-- Read requests or observations by source position. Use after validating the tags. -/
def inOrder {α : Type} (xs : List α) (order : List Nat) :=
  order.filterMap fun i => xs[i]?

def checkDependencyOrder (rs : List Request) (order : List Nat) : Option (List Request) :=
  if DependencyOrder (rs.map Request.tx) order then some (inOrder rs order) else none

theorem checkDependencyOrder_eq_some_iff {rs rs' : List Request} {order : List Nat} :
    checkDependencyOrder rs order = some rs' ↔
      DependencyOrder (rs.map Request.tx) order ∧ inOrder rs order = rs' := by
  simp [checkDependencyOrder]

variable {α : Type} {tx : α → Transaction} {xs ys zs : List α} {moves more : List Nat}

private theorem inOrder_range (xs : List α) : inOrder xs (List.range xs.length) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [inOrder, List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
      List.getElem?_cons_zero, List.filterMap_map, Function.comp_def, List.getElem?_cons_succ]
    exact congrArg (x :: ·) ih

/-- No entry is dropped when the tags are in bounds. -/
theorem inOrder_map_some {order : List Nat} (valid : ∀ i ∈ order, i < xs.length) :
    (inOrder xs order).map some = order.map fun i => xs[i]? := by
  rw [inOrder, List.map_filterMap_some_eq_filter_map_isSome, List.filter_eq_self]
  simpa using valid

private theorem reorder_append (h : reorder tx moves xs = some ys)
    (k : reorder tx more ys = some zs) : reorder tx (moves ++ more) xs = some zs := by
  unfold reorder at *
  simp [List.foldlM_append, h, k]

private theorem reorder_tail (x : α) (h : reorder tx moves xs = some ys) :
    reorder tx (moves.map Nat.succ) (x :: xs) = some (x :: ys) := by
  induction moves generalizing xs with
  | nil => simp [reorder] at h; cases h; rfl
  | cons i rest ih =>
    simp [reorder, Option.bind_eq_some_iff] at h
    obtain ⟨mid, first, tail⟩ := h
    have next := ih tail
    simpa [reorder, swapAt, first] using next

/-- Move x across the prefix, starting with its immediate predecessor. -/
private theorem reorder_front (x : α) (pre post : List α)
    (h : ∀ y ∈ pre, Independent (tx y) (tx x)) :
    reorder tx (List.range pre.length).reverse (pre ++ x :: post) =
      some (x :: (pre ++ post)) := by
  induction pre with
  | nil => rfl
  | cons y pre ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.length_cons, List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse]
    exact reorder_append (reorder_tail y (ih h.2)) (by simp [reorder, swapAt, h.1])

-- The remaining source tags stay sorted. Every tag before the next target
-- head therefore forms an inversion with it, even after earlier removals.
private theorem plan {txs : List Transaction} {src dst : List Nat}
    (valid : ∀ i ∈ src, i < txs.length) (sorted : src.Pairwise (· < ·))
    (perm : dst.Perm src)
    (pairs : dst.Pairwise fun i j => i < j ∨ ∀ a ∈ txs[i]?, ∀ b ∈ txs[j]?, Independent b a) :
    ∃ moves, ∀ {α : Type} (tx : α → Transaction) (xs : List α), xs.map tx = txs →
      reorder tx moves (inOrder xs src) = some (inOrder xs dst) := by
  induction dst generalizing src with
  | nil =>
    cases perm.nil_eq
    exact ⟨[], fun _ _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    have tailPerm := (perm.trans List.perm_middle).cons_inv
    have sub : (pre ++ post).Sublist (pre ++ i :: post) :=
      List.Sublist.append (.refl _) (.cons i (.refl _))
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp pairs
    obtain ⟨moves, replay⟩ := ih (fun j hj => valid j (sub.subset hj))
      (sorted.sublist sub) tailPerm tail
    refine ⟨(List.range pre.length).reverse ++ moves.map Nat.succ, ?_⟩
    intro α tx xs htx
    subst txs
    rw [List.length_map] at valid
    have hi := valid i (by simp)
    have disjoint : ∀ y ∈ inOrder xs pre, Independent (tx y) (tx xs[i]) := by
      intro y hy
      obtain ⟨j, hj, get⟩ := List.mem_filterMap.mp hy
      have lt := (List.pairwise_append.mp sorted).2.2 j hj i List.mem_cons_self
      have inRest := tailPerm.mem_iff.mpr (List.mem_append_left post hj)
      have inv := (first j inRest).resolve_left (Nat.not_lt_of_ge (Nat.le_of_lt lt))
      exact inv (tx xs[i]) (by simp [hi]) (tx y) (by simp [get])
    have front := reorder_front xs[i] (inOrder xs pre) (inOrder xs post) disjoint
    have len : (inOrder xs pre).length = pre.length := by
      simpa using congrArg List.length
        (inOrder_map_some (fun j hj => valid j (List.mem_append_left (i :: post) hj)))
    rw [len] at front
    have back := reorder_tail xs[i] (replay tx xs rfl)
    simp only [inOrder, List.filterMap_append] at back
    simpa only [inOrder, List.filterMap_append, List.filterMap_cons, List.getElem?_eq_getElem hi]
      using reorder_append front back

/-- One list of checked swaps works for every payload with this transaction
sequence, including requests with witnesses and observations with errors. -/
theorem DependencyOrder.reorder_exists {txs : List Transaction} {order : List Nat}
    (h : DependencyOrder txs order) :
    ∃ moves, ∀ {α : Type} (tx : α → Transaction) (xs : List α), xs.map tx = txs →
      reorder tx moves xs = some (inOrder xs order) := by
  obtain ⟨moves, replay⟩ := plan (fun _ hi => List.mem_range.mp hi) List.pairwise_lt_range h.1 h.2
  refine ⟨moves, ?_⟩
  intro α tx xs htx
  subst txs
  simpa only [List.length_map, inOrder_range] using replay tx xs rfl

private theorem run_transactions {u final : View} {rs : List Request} {trace : List Observation}
    (exec : run u rs = some (final, trace)) :
    trace.map (fun o => o.request.tx) = rs.map Request.tx := by
  induction rs generalizing u trace with
  | nil => simp [run] at exec; simp [← exec.2]
  | cons r rs ih =>
    obtain ⟨_, _, _, _, tail, rfl⟩ := run_cons.mp exec
    simp [observe, ih tail]

/-- A successful traversal in source order gives exactly the same final
lookup function and all complete observations indexed by the target tags. -/
theorem run_dependencyOrder {u final : View} {rs : List Request} {trace : List Observation}
    {order : List Nat} (exec : run u rs = some (final, trace))
    (h : DependencyOrder (rs.map Request.tx) order) :
    run u (inOrder rs order) = some (final, inOrder trace order) := by
  obtain ⟨_, replay⟩ := h.reorder_exists
  obtain ⟨_, moved, done⟩ := run_reorder exec (replay Request.tx rs rfl)
  rw [replay (fun o : Observation => o.request.tx) trace (run_transactions exec)] at moved
  exact (Option.some.inj moved).symm ▸ done

end LeanMiniscript.Extraction.Utxo
