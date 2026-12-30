import LeanMiniscript.Extraction.UtxoTrace

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin

variable {u final : View} {rs : List Request} {trace : List Observation}
  {k : OutPoint} {out : TxOutput} {tx : Transaction} {spent : Array TxOutput}

theorem Ready.ordered (h : Ready u tx) (hp : prevouts u tx = some spent) :
    spent.size = tx.inputs.size ∧
      ∀ i : Fin tx.inputs.size, spent[i.val]? = u tx.inputs[i.val].previousOutput := by
  obtain ⟨xs, found, order⟩ := h.resolve
  rw [hp, Option.some.injEq] at found
  subst xs
  have len : spent.size = tx.inputs.size := by
    simpa using congrArg List.length order
  refine ⟨len, fun i => ?_⟩
  have pos : i.val < spent.size := len.symm ▸ i.isLt
  have atIndex := congrArg (fun l => l[i.val]?) order
  simpa [i.isLt, pos] using atIndex

/-- Split an execution at a request boundary. The prefix produces exactly
as many observations as requests, even when a script failed. -/
theorem run_split {before after : List Request}
    (exec : run u (before ++ after) = some (final, trace)) :
    ∃ mid left right, run u before = some (mid, left) ∧ run mid after = some (final, right) ∧
      left.length = before.length ∧ trace = left ++ right := by
  induction before generalizing u trace with
  | nil => exact ⟨u, [], trace, rfl, exec, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨hr, xs, tail, hp, rest, rfl⟩ := run_cons.mp exec
    obtain ⟨mid, left, right, first, last, len, rfl⟩ := ih rest
    exact ⟨mid, observe r xs :: left, right, run_cons.mpr ⟨hr, xs, left, hp, first, rfl⟩,
      last, by simp [len], rfl⟩

def Untouched (rs : List Request) (k : OutPoint) : Prop :=
  ∀ r ∈ rs, k ∉ touched r.tx

/-- Only the most recent creator can supply the output. The same key
may have been spent and recreated earlier in the execution. -/
def Source (u : View) (rs : List Request) (k : OutPoint) (out : TxOutput) : Prop :=
  (u k = some out ∧ Untouched rs k) ∨
    ∃ before r after i, rs = before ++ r :: after ∧ outputKey r.tx i = k ∧
      r.tx.outputs[i]? = some out ∧ Untouched after k

private theorem run_untouched (exec : run u rs = some (final, trace)) (same : Untouched rs k) :
    final k = u k := by
  induction rs generalizing u trace with
  | nil => simp [run] at exec; rw [exec.1]
  | cons r rs ih =>
    obtain ⟨_, _, _, _, rest, _⟩ := run_cons.mp exec
    exact (ih rest (fun a ha => same a (List.mem_cons_of_mem _ ha))).trans
      (update_untouched (same r List.mem_cons_self))

/-- Successful traversal determines provenance in both directions, without
assuming globally distinct transaction identifiers. -/
theorem run_lookup (exec : run u rs = some (final, trace)) :
    final k = some out ↔ Source u rs k out := by
  constructor
  · intro found
    induction rs generalizing u trace with
    | nil =>
      simp [run] at exec
      exact .inl ⟨exec.1 ▸ found, by simp [Untouched]⟩
    | cons r rs ih =>
      obtain ⟨hr, _, _, _, rest, _⟩ := run_cons.mp exec
      rcases ih rest with ⟨head, same⟩ | ⟨before, a, after, i, eq, key, value, same⟩
      · by_cases made : k ∈ created r.tx
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp made
          have bound := List.mem_range.mp hi
          rw [update_created hr i bound] at head
          exact .inr ⟨[], r, rs, i, rfl, rfl, (Array.getElem?_eq_getElem bound).trans head, same⟩
        · have untouched : k ∉ touched r.tx := by
            simp only [touched, List.mem_append, not_or]
            exact ⟨fun h => by rw [update_consumed h] at head; contradiction, made⟩
          rw [update_untouched untouched] at head
          exact .inl ⟨head, by simpa [Untouched, untouched] using same⟩
      · exact .inr ⟨r :: before, a, after, i, by simp [eq], key, value, same⟩
  · rintro (⟨initial, same⟩ | ⟨before, r, after, i, rfl, rfl, value, same⟩)
    · exact (run_untouched exec same).trans initial
    · obtain ⟨_, _, _, _, suffix, _, _⟩ := run_split exec
      obtain ⟨hr, _, _, _, rest, _⟩ := run_cons.mp suffix
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp value
      exact (run_untouched rest same).trans (update_created hr i hi)

/-- The observation at any request position carries exactly the unspent
outputs from the preceding requests and the initial view, in input order. -/
theorem run_resolves {before after : List Request} {r : Request}
    (exec : run u (before ++ r :: after) = some (final, trace)) :
    ∃ spent, (trace)[before.length]? = some (observe r spent) ∧ Ordinary r.tx ∧
      spent.size = r.tx.inputs.size ∧
      ∀ (i : Fin r.tx.inputs.size) (out : TxOutput),
        spent[i.val]? = some out ↔ Source u before r.tx.inputs[i.val].previousOutput out := by
  obtain ⟨mid, left, _, first, last, len, rfl⟩ := run_split exec
  obtain ⟨hr, xs, _, hp, _, rfl⟩ := run_cons.mp last
  obtain ⟨count, order⟩ := hr.ordered hp
  refine ⟨xs, ?_, hr.1, count, fun i out => ?_⟩
  · rw [List.getElem?_append_right (Nat.le_of_eq len), len, Nat.sub_self]
    rfl
  · rw [order, run_lookup first]

end LeanMiniscript.Extraction.Utxo
