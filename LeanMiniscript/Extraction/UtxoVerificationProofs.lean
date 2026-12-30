import LeanMiniscript.Extraction.VerificationErrorProofs
import LeanMiniscript.Extraction.UtxoProvenance

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin LeanMiniscript.Script VerifyBoundary

variable {u final : View} {before after : List Request} {r : Request} {trace : List Observation}
  {tx : Transaction} {spent : Array TxOutput}

/-- The whole signing vector is determined by the initial view and the
preceding requests. This definition does not inspect the execution trace. -/
def InputsFrom (u : View) (before : List Request) (tx : Transaction) (spent : Array TxOutput) : Prop :=
  spent.size = tx.inputs.size ∧ ∀ i : Fin tx.inputs.size,
    Source u before tx.inputs[i.val].previousOutput spent[i.val]!

theorem run_spent_iff (exec : run u (before ++ r :: after) = some (final, trace)) :
    (trace)[before.length]? = some (observe r spent) ↔ InputsFrom u before r.tx spent := by
  obtain ⟨xs, atPos, _, count, order⟩ := run_resolves exec
  rw [atPos, Option.some.injEq]
  constructor
  · intro eq
    have h : xs = spent := congrArg Observation.spent eq
    subst spent
    refine ⟨count, fun i => (order i _).mp ?_⟩
    have hi : i.val < xs.size := count.symm ▸ i.isLt
    simp [hi]
  · rintro ⟨len, sources⟩
    suffices xs = spent by rw [this]
    apply Array.ext (count.trans len.symm)
    intro i hi hj
    have bound : i < r.tx.inputs.size := count ▸ hi
    have h := (order ⟨i, bound⟩ _).mpr (sources ⟨i, bound⟩)
    simpa [hi, hj] using h

theorem Ordinary.setup (h : Ordinary tx) (len : spent.size = tx.inputs.size)
    (i : Fin tx.inputs.size) :
    TxContext.fromTaproot ⟨tx, spent, i.val, none, .keyPath⟩ .base =
      .ok (inputContext tx spent i.val) := by
  classical
  have widths : HashWidths tx := by
    intro input mem
    have key : input.previousOutput ∈ consumed tx :=
      List.mem_map.mpr ⟨input, by simpa using mem, rfl⟩
    exact (h.2.2.2.2.2 _ key).1
  rw [prepareInput_eq, prepareInput, if_pos ⟨i.isLt, Nat.lt_of_lt_of_le i.isLt h.2.1⟩,
    if_pos len, if_pos widths]

/-- Every input of every recorded request has a valid initial context,
regardless of flags or the outcome of Script execution. -/
theorem run_setup (exec : run u (before ++ r :: after) = some (final, trace)) :
    ∃ xs, (trace)[before.length]? = some (observe r xs) ∧ InputsFrom u before r.tx xs ∧
      ∀ i : Fin r.tx.inputs.size,
        TxContext.fromTaproot ⟨r.tx, xs, i.val, none, .keyPath⟩ .base =
          .ok (inputContext r.tx xs i.val) := by
  obtain ⟨xs, atPos, ordinary, count, _⟩ := run_resolves exec
  exact ⟨xs, atPos, (run_spent_iff exec).mp atPos, ordinary.setup count⟩

/-- Each recorded slot contains a script verdict even for non-admissible
flags. Neither context construction nor a model-only error can occupy it. -/
theorem run_verdict (exec : run u (before ++ r :: after) = some (final, trace))
    (i : Fin r.tx.inputs.size) :
    ∃ v : Verdict, ((trace)[before.length]?.bind fun o => o.results[i.val]?) =
      some (v.mapError .verification) ∧ ∀ reason, v ≠ .error (.unsupported reason) := by
  obtain ⟨xs, atPos, _, setup⟩ := run_setup exec
  rw [atPos]
  simp only [Option.bind_some, observe, Array.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq]
  have result := verifyTransactionInput_eq_core r.flags r.tx xs i.val (r.witness i)
  simp only [setup i] at result
  refine ⟨_, result, ?_⟩
  intro reason unsupported
  exact transaction_supported r.flags r.tx xs i.val (r.witness i) reason (by rw [result, unsupported]; rfl)

/-- The reference side uses only the initial view, prefix, transaction, flags and witness.
No setup failure is possible. Script errors still occupy their input slots. -/
theorem run_decides (exec : run u (before ++ r :: after) = some (final, trace))
    (valid : r.flags.Admissible) (i : Fin r.tx.inputs.size) (result : InputResult) :
    ((trace)[before.length]?.bind fun o => o.results[i.val]?) = some result ↔
      ∃ xs v, InputsFrom u before r.tx xs ∧
        ScriptDecides r.flags r.tx xs i.val (r.witness i) (inputContext r.tx xs i.val) v ∧
        result = v.mapError .verification := by
  obtain ⟨xs, atPos, sources, setup⟩ := run_setup exec
  have prepared := setup i
  rw [prepareInput_eq] at prepared
  rw [atPos]
  simp only [Option.bind_some, observe, Array.getElem?_ofFn, i.isLt, ↓reduceDIte,
    Option.some.injEq, transaction_decides _ valid, InputDecides, prepared]
  constructor
  · rintro ⟨v, path, eq⟩
    exact ⟨xs, v, sources, path, eq⟩
  · rintro ⟨ys, v, src, path, eq⟩
    have same := Option.some.inj (atPos.symm.trans ((run_spent_iff exec).mpr src))
    have h : xs = ys := congrArg Observation.spent same
    subst ys
    exact ⟨v, path, eq⟩

end LeanMiniscript.Extraction.Utxo
