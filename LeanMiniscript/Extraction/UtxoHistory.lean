import LeanMiniscript.Extraction.UtxoVerificationProofs

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin

variable {u mid final : View} {history before after : List Request} {r : Request}
  {past log : List Observation} {k : OutPoint} {out : TxOutput}

/-- A second traversal starts at the exact view left by the first.
Both observations and script failures retain their original order. -/
theorem run_append (first : run u history = some (mid, past))
    (second : run mid before = some (final, log)) :
    run u (history ++ before) = some (final, past ++ log) := by
  induction history generalizing u past with
  | nil =>
    simp [run] at first
    obtain ⟨rfl, rfl⟩ := first
    exact second
  | cons r rs ih =>
    obtain ⟨ready, spent, tail, hp, rest, rfl⟩ := run_cons.mp first
    exact run_cons.mpr ⟨ready, spent, tail ++ log, hp, ih rest, rfl⟩

private theorem untouched_append :
    Untouched (history ++ before) k ↔ Untouched history k ∧ Untouched before k := by
  simp only [Untouched, List.forall_mem_append]

/-- Eliminate an intermediate view from a source claim. Only the history
has to have run. A later creator supersedes an earlier source of the key. -/
theorem source_append_iff (first : run u history = some (mid, past)) :
    Source mid before k out ↔ Source u (history ++ before) k out := by
  constructor
  · rintro (⟨lookup, same⟩ | ⟨left, creator, right, i, rfl, key, value, same⟩)
    · rcases (run_lookup first).mp lookup with ⟨initial, old⟩ | ⟨left, creator, right, i, eq, key, value, old⟩
      · exact .inl ⟨initial, untouched_append.mpr ⟨old, same⟩⟩
      · exact .inr ⟨left, creator, right ++ before, i, by simp [eq], key, value,
          untouched_append.mpr ⟨old, same⟩⟩
    · exact .inr ⟨history ++ left, creator, right, i, by simp, key, value, same⟩
  · rintro (⟨initial, same⟩ | ⟨left, creator, right, i, eq, key, value, same⟩)
    · obtain ⟨old, later⟩ := untouched_append.mp same
      exact .inl ⟨(run_lookup first).mpr (.inl ⟨initial, old⟩), later⟩
    · rcases List.append_eq_append_iff.mp eq with ⟨later, _, suffix⟩ | ⟨rest, pre, post⟩
      · exact .inr ⟨later, creator, right, i, suffix, key, value, same⟩
      · cases rest with
        | nil => exact .inr ⟨[], creator, right, i, post.symm, key, value, same⟩
        | cons a tail =>
          simp only [List.cons_append, List.cons.injEq] at post
          obtain ⟨rfl, rfl⟩ := post
          obtain ⟨old, later⟩ := untouched_append.mp same
          exact .inl ⟨(run_lookup first).mpr (.inr ⟨left, creator, tail, i, pre, key, value, old⟩), later⟩

theorem inputsFrom_append_iff {tx : Transaction} {spent : Array TxOutput}
    (first : run u history = some (mid, past)) :
    InputsFrom mid before tx spent ↔ InputsFrom u (history ++ before) tx spent := by
  simp only [InputsFrom, source_append_iff first]

/-- Every slot in the second trace refers back to the original view or
an unspent output of either prefix, including dependent transactions. -/
theorem run_resolves_from (first : run u history = some (mid, past))
    (second : run mid (before ++ r :: after) = some (final, log)) :
    ∃ spent, log[before.length]? = some (observe r spent) ∧ spent.size = r.tx.inputs.size ∧
      ∀ (i : Fin r.tx.inputs.size) (out : TxOutput),
        spent[i.val]? = some out ↔ Source u (history ++ before) r.tx.inputs[i.val].previousOutput out := by
  obtain ⟨spent, pos, _, size, order⟩ := run_resolves second
  exact ⟨spent, pos, size, fun i out => (order i out).trans (source_append_iff first)⟩

end LeanMiniscript.Extraction.Utxo
