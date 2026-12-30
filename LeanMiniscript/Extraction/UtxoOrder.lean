import LeanMiniscript.Bitcoin.Deserialization
import LeanMiniscript.Extraction.TransactionVerification

namespace LeanMiniscript.Extraction.Utxo

open LeanMiniscript.Bitcoin

/-! A lookup model for ordinary transactions. Each step checks availability and
freshness and records every output. Script checks are separate. -/

abbrev View := OutPoint → Option TxOutput

local instance : DecidableEq OutPoint
  | ⟨h, i⟩, ⟨g, j⟩ => decidable_of_iff (h = g ∧ i = j) (by simp)

def consumed (tx : Transaction) : List OutPoint :=
  tx.inputs.toList.map TxInput.previousOutput

def outputKey (tx : Transaction) (i : Nat) : OutPoint :=
  ⟨tx.txid, UInt32.ofNat i⟩

def created (tx : Transaction) : List OutPoint :=
  (List.range tx.outputs.size).map (outputKey tx)

def touched (tx : Transaction) := consumed tx ++ created tx

/-- Excludes shared spends, either direction of dependency and output collisions. -/
def Independent (a b : Transaction) : Prop :=
  ∀ k ∈ touched a, k ∉ touched b

/-- The null outpoint is excluded even for a transaction with multiple inputs.
Both vectors have representable zero-based indices. -/
def Ordinary (tx : Transaction) : Prop :=
  0 < tx.inputs.size ∧ tx.inputs.size ≤ 2^32 ∧
  0 < tx.outputs.size ∧ tx.outputs.size ≤ 2^32 ∧
  (consumed tx).Nodup ∧ ∀ k ∈ consumed tx,
    k.txid.size = 32 ∧ k ≠ ⟨⟨Array.replicate 32 0⟩, 0xffffffff⟩

def Ready (u : View) (tx : Transaction) : Prop :=
  Ordinary tx ∧ (∀ k ∈ consumed tx, (u k).isSome) ∧
    ∀ k ∈ created tx, (u k).isNone

instance (u : View) (tx : Transaction) : Decidable (Ready u tx) := by
  unfold Ready Ordinary
  infer_instance

instance (a b : Transaction) : Decidable (Independent a b) := by
  unfold Independent
  infer_instance

def update (u : View) (tx : Transaction) (k : OutPoint) : Option TxOutput :=
  if k ∈ consumed tx then none
  else if k ∈ created tx then tx.outputs[k.index.toNat]?
  else u k

def step (u : View) (tx : Transaction) : Option View :=
  if Ready u tx then some (update u tx) else none

/-- Missing prevouts fail the whole traversal. -/
def prevouts (u : View) (tx : Transaction) : Option (Array TxOutput) :=
  ((consumed tx).mapM u).map List.toArray

variable {u : View} {a b : Transaction} {k : OutPoint}

theorem Independent.symm (h : Independent a b) : Independent b a :=
  fun key hb ha => h key ha hb

theorem update_consumed (h : k ∈ consumed a) : update u a k = none := by
  simp [update, h]

/-- Every output is installed under its own wire-order txid and unwrapped index. -/
theorem update_created (ha : Ready u a) (i : Nat) (hi : i < a.outputs.size) :
    update u a (outputKey a i) = some a.outputs[i] := by
  have mem : outputKey a i ∈ created a :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have fresh := Option.isNone_iff_eq_none.mp (ha.2.2 _ mem)
  have unspent : outputKey a i ∉ consumed a := by
    intro spent
    have present := ha.2.1 _ spent
    simp [fresh] at present
  have bound := Nat.lt_of_lt_of_le hi ha.1.2.2.2.1
  have index : (outputKey a i).index.toNat = i := Nat.mod_eq_of_lt bound
  simp [update, unspent, mem, index, hi]

theorem update_untouched (h : k ∉ touched a) : update u a k = u k := by
  simp only [touched, List.mem_append, not_or] at h
  simp [update, h.1, h.2]

theorem ready_after (ha : Ready u a) (h : Independent a b) : Ready (update u b) a := by
  refine ⟨ha.1, ?_, ?_⟩
  · intro key hk
    rw [update_untouched (h key (List.mem_append_left _ hk))]
    exact ha.2.1 key hk
  · intro key hk
    rw [update_untouched (h key (List.mem_append_right _ hk))]
    exact ha.2.2 key hk

theorem update_commute (h : Independent a b) (key : OutPoint) :
    update (update u a) b key = update (update u b) a key := by
  by_cases ha : key ∈ touched a
  · rw [update_untouched (h key ha), update, update, update_untouched (h key ha)]
  · rw [update_untouched ha, update, update_untouched ha]
    rfl

/-- Both orders succeed with one common final lookup function. -/
theorem step_commute (ha : Ready u a) (hb : Ready u b) (h : Independent a b) :
    ∃ final : View, ((step u a).bind (step · b)) = some final ∧
      ((step u b).bind (step · a)) = some final := by
  refine ⟨update (update u a) b, ?_, ?_⟩
  · simp [step, ha, ready_after hb h.symm]
  · rw [show update (update u a) b = update (update u b) a from funext (update_commute h)]
    simp [step, hb, ready_after ha h]

private theorem collect (keys : List OutPoint) (v : View)
    (present : ∀ key ∈ keys, (u key).isSome)
    (same : ∀ key ∈ keys, v key = u key) :
    ∃ xs, keys.mapM u = some xs ∧ keys.mapM v = some xs ∧
      xs.map some = keys.map u := by
  induction keys with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons key rest ih =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (present key (by simp))
    obtain ⟨xs, hu, hv, order⟩ := ih (fun k hk => present k (by simp [hk]))
      (fun k hk => same k (by simp [hk]))
    refine ⟨x :: xs, ?_⟩
    simp [List.mapM_cons, same key (by simp), hx, hu, hv, order]

/-- Every ready transaction resolves its inputs in order, including when
later transactions depend on its outputs. -/
theorem Ready.resolve (ha : Ready u a) :
    ∃ spent, prevouts u a = some spent ∧
      spent.toList.map some = a.inputs.toList.map (fun i => u i.previousOutput) := by
  obtain ⟨xs, found, _, order⟩ := collect (consumed a) u ha.2.1 (fun _ _ => rfl)
  exact ⟨xs.toArray, by simp [prevouts, found], by simpa [consumed, Function.comp_def] using order⟩

/-- A single array works before and after the other transaction. The list
identity specifies every position, including the length, in input order. -/
theorem prevouts_preserved (ha : Ready u a) (h : Independent a b) :
    ∃ spent, prevouts u a = some spent ∧ prevouts (update u b) a = some spent ∧
      spent.toList.map some = a.inputs.toList.map (fun i => u i.previousOutput) := by
  obtain ⟨xs, before, after, order⟩ := collect (consumed a) (update u b) ha.2.1
    (fun key hk => update_untouched (h key (List.mem_append_left _ hk)))
  refine ⟨xs.toArray, ?_, ?_, ?_⟩
  · simp [prevouts, before]
  · simp [prevouts, after]
  · simpa [consumed, Function.comp_def] using order

/-- The outer option distinguishes missing prevouts from verifier errors. -/
def verifyAt (u : View) (tx : Transaction) (flags : CoreVerificationFlags)
    (index : Fin tx.inputs.size) (witness : List ByteArray) :
    Option (Except TransactionVerificationError Unit) :=
  (prevouts u tx).map fun spent => verifyTransactionInput flags tx spent index.val witness

/-- For each valid input the same complete verifier result is present in both
views. Apply with `h.symm` and the other readiness proof for the reverse order. -/
theorem verify_preserved (ha : Ready u a) (h : Independent a b)
    (flags : CoreVerificationFlags) (index : Fin a.inputs.size) (witness : List ByteArray) :
    ∃ spent, prevouts u a = some spent ∧ prevouts (update u b) a = some spent ∧
      verifyAt u a flags index witness =
        some (verifyTransactionInput flags a spent index.val witness) ∧
      verifyAt (update u b) a flags index witness =
        some (verifyTransactionInput flags a spent index.val witness) := by
  obtain ⟨spent, before, after, _⟩ := prevouts_preserved ha h
  refine ⟨spent, before, after, ?_, ?_⟩
  · rw [verifyAt, before]
    rfl
  · rw [verifyAt, after]
    rfl

theorem verify_ok_after (ha : Ready u a) (h : Independent a b)
    (flags : CoreVerificationFlags) (index : Fin a.inputs.size) (witness : List ByteArray)
    (ok : verifyAt u a flags index witness = some (.ok ())) :
    verifyAt (update u b) a flags index witness = some (.ok ()) := by
  obtain ⟨_, _, _, before, after⟩ := verify_preserved ha h flags index witness
  exact after.trans (before.symm.trans ok)

end LeanMiniscript.Extraction.Utxo
