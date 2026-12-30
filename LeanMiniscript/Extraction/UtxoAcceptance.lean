import LeanMiniscript.Extraction.UtxoHistory

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin LeanMiniscript.Script VerifyBoundary

variable {u mid final : View} {history rs : List Request} {r : Request}
  {past log : List Observation} {spent : Array TxOutput}

private theorem positions_cons (P : List Request → Request → Prop) :
    (∀ pre a post, r :: rs = pre ++ a :: post → P pre a) ↔
      P [] r ∧ ∀ pre a post, rs = pre ++ a :: post → P (r :: pre) a := by
  constructor
  · intro h
    exact ⟨h [] r rs rfl, fun pre a post eq => h (r :: pre) a post (by simp [eq])⟩
  · rintro ⟨head, tail⟩ (_ | ⟨b, pre⟩) a post eq
    · cases eq
      exact head
    · cases eq
      exact tail pre a post rfl

theorem observe_all_ok_iff :
    (∀ result ∈ (observe r spent).results, result = .ok ()) ↔
      ∀ i : Fin r.tx.inputs.size,
        verifyTransactionInput r.flags r.tx spent i.val (r.witness i) = .ok () := by
  simp [observe, Array.mem_ofFn]

/-- An execution with only successful results exists exactly when every
step is ready and every input passes against its pre-step view. This also
accounts for missing or duplicate inputs, which prevent a trace entirely. -/
theorem run_all_ok_iff :
    (∃ log, run u rs = some (final, log) ∧ ∀ o ∈ log, ∀ result ∈ o.results, result = .ok ()) ↔
      final = rs.foldl (fun v a => update v a.tx) u ∧
      ∀ pre r post, rs = pre ++ r :: post →
        let v := pre.foldl (fun v a => update v a.tx) u
        Ready v r.tx ∧ ∀ i, verifyAt v r.tx r.flags i (r.witness i) = some (.ok ()) := by
  induction rs generalizing u with
  | nil => simp [run, eq_comm]
  | cons r rs ih =>
    rw [positions_cons]
    simp only [List.foldl_cons, List.foldl_nil]
    constructor
    · rintro ⟨_, exec, all⟩
      obtain ⟨ready, xs, tail, hp, rest, rfl⟩ := run_cons.mp exec
      obtain ⟨head, later⟩ := List.forall_mem_cons.mp all
      obtain ⟨last, steps⟩ := ih.mp ⟨tail, rest, later⟩
      refine ⟨last, ⟨ready, fun i => ?_⟩, steps⟩
      simp [verifyAt, hp, observe_all_ok_iff.mp head i]
    · rintro ⟨last, ⟨ready, checks⟩, steps⟩
      obtain ⟨xs, hp, _⟩ := ready.resolve
      obtain ⟨tail, rest, later⟩ := ih.mpr ⟨last, steps⟩
      refine ⟨_, run_cons.mpr ⟨ready, xs, tail, hp, rest, rfl⟩,
        List.forall_mem_cons.mpr ⟨observe_all_ok_iff.mpr ?_, later⟩⟩
      intro i
      simpa [verifyAt, hp] using checks i

/-- At any single position, all recorded inputs succeed exactly when the
Lean Core model accepts each one using a common vector from the full
history. No condition on the other script verdicts or flags is needed. -/
theorem run_request_ok_iff_core {pre post : List Request}
    (first : run u history = some (mid, past))
    (second : run mid (pre ++ r :: post) = some (final, log)) :
    (∃ o, log[pre.length]? = some o ∧ ∀ result ∈ o.results, result = .ok ()) ↔
      ∃ xs, InputsFrom u (history ++ pre) r.tx xs ∧
        ∀ i : Fin r.tx.inputs.size,
          coreVerifyScript r.flags (inputContext r.tx xs i.val)
            (transactionSignatureOracle r.tx i.val xs[i.val]!.amount)
            (checkNativeTaprootKeyPath CryptoOracle.pureLeanSchnorr ⟨r.tx, xs, i.val, none, .keyPath⟩)
            r.tx.inputs[i.val].scriptSig xs[i.val]!.scriptPubKey (r.witness i) = .ok () := by
  obtain ⟨xs, pos, _, setup⟩ := run_setup second
  have unique (ys : Array TxOutput) :
      InputsFrom u (history ++ pre) r.tx ys ↔ xs = ys := by
    rw [← inputsFrom_append_iff first, ← run_spent_iff second, pos, Option.some.injEq]
    exact ⟨congrArg Observation.spent, fun h => congrArg (observe r) h⟩
  simp only [pos, Option.some.injEq, exists_eq_left', observe_all_ok_iff, unique]
  apply forall_congr'
  intro i
  rw [verifyTransactionInput_eq_core]
  simp only [setup i, getElem!_pos r.tx.inputs i.val i.isLt]
  cases coreVerifyScript _ _ _ _ _ _ _ <;> simp [Except.mapError]

/-- All input checks use the same signing vector, with setup supplied by
the checked step. Only the current request needs admissible flags. -/
theorem observe_decides_iff (ready : Ready u r.tx) (hp : prevouts u r.tx = some spent)
    (valid : r.flags.Admissible) :
    (∀ result ∈ (observe r spent).results, result = .ok ()) ↔
      ∀ i : Fin r.tx.inputs.size, ScriptDecides r.flags r.tx spent i.val (r.witness i)
        (inputContext r.tx spent i.val) (.ok ()) := by
  rw [observe_all_ok_iff]
  apply forall_congr'
  intro i
  have prepared := Ordinary.setup ready.1 (ready.ordered hp).1 i
  rw [prepareInput_eq] at prepared
  rw [transaction_decides _ valid, InputDecides, prepared]
  constructor
  · rintro ⟨v, path, success⟩
    cases v with
    | error => contradiction
    | ok => exact path
  · exact fun path => ⟨_, path, rfl⟩

/-- Only the second trace is tested for script acceptance. Its sources
refer to the original view, even if a creator in the first trace failed
a script check. The checked traversal still installs such outputs. -/
theorem run_all_decide_iff (first : run u history = some (mid, past))
    (second : run mid rs = some (final, log))
    (valid : ∀ r ∈ rs, r.flags.Admissible) :
    (∀ o ∈ log, ∀ result ∈ o.results, result = .ok ()) ↔
      ∀ pre r post, rs = pre ++ r :: post →
        ∃ xs, InputsFrom u (history ++ pre) r.tx xs ∧
          ∀ i : Fin r.tx.inputs.size, ScriptDecides r.flags r.tx xs i.val (r.witness i)
            (inputContext r.tx xs i.val) (.ok ()) := by
  induction rs generalizing history mid past log with
  | nil => simp [run] at second; simp [second.2]
  | cons r rs ih =>
    have atHead (ys : Array TxOutput) :=
      run_spent_iff (spent := ys) (before := []) (r := r) (after := rs) second
    obtain ⟨ready, xs, tail, hp, rest, rfl⟩ := run_cons.mp second
    obtain ⟨flags, later⟩ := List.forall_mem_cons.mp valid
    have one : run mid [r] = some (update mid r.tx, [observe r xs]) :=
      run_cons.mpr ⟨ready, xs, [], hp, rfl, rfl⟩
    rw [List.forall_mem_cons, observe_decides_iff ready hp flags, positions_cons]
    apply and_congr
    · simp only [← inputsFrom_append_iff first, ← atHead, List.getElem?_cons_zero, List.length_nil,
        Option.some.injEq]
      constructor
      · exact fun h => ⟨xs, rfl, h⟩
      · rintro ⟨ys, eq, h⟩
        have same : xs = ys := congrArg Observation.spent eq
        exact same.symm ▸ h
    · simpa only [List.append_assoc, List.singleton_append] using ih (run_append first one) rest later

end LeanMiniscript.Extraction.Utxo
