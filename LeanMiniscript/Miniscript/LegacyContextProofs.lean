import LeanMiniscript.Miniscript.LegacyContext
import LeanMiniscript.Miniscript.TypeInferenceProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Properties

/-- Exact domain of the checked compiler, including rejection when the
satisfaction op-count analysis has no path. -/
theorem compile_iff (t : Target) (f : CoreFragment) :
    (compile? t f).isSome = true ↔
      (∃ mods, HasType .p2wsh f ⟨.B, mods⟩) ∧ fragmentAllowed f = true ∧
      (∃ bytes, serializeScript (compileConcrete f) = .ok bytes ∧ bytes.size ≤ t.consensusScriptLimit) ∧
      ∃ ops, maxSatisfactionOpCount f = some ops ∧ ops ≤ MAX_OPS_PER_SCRIPT := by
  constructor
  · intro h
    obtain ⟨c, _⟩ := Option.isSome_iff_exists.mp h
    have ht := c.typed
    have eq : c.ty = ⟨.B, c.ty.mods⟩ := by rw [← c.topLevel]
    exact ⟨⟨c.ty.mods, eq ▸ ht⟩, c.allowed, ⟨_, c.serialized, c.sizeBound⟩, _, c.estimated, c.opsBound⟩
  · rintro ⟨⟨mods, typed⟩, ok, ⟨b, hs, size⟩, ops, ho, limit⟩
    simp [compile?, inferTyped_complete typed, ok, bind, Option.bind]
    split <;> simp_all

theorem standardBare_iff (f : CoreFragment) :
    (compileStandardBare? f).isSome = true ↔
      bareStandardTemplate f = true ∧ (compile? .bare f).isSome = true := by
  cases h : bareStandardTemplate f <;> simp [compileStandardBare?, h]

theorem consensus_script_size {t f} (c : Compiled t f) :
    c.bytes.size ≤ (match t with | .bare => 10000 | .p2sh => 520) := by
  cases t <;> exact c.sizeBound

theorem consensus_satisfaction_op_bound {t f} (c : Compiled t f) :
    ∃ dynamic, (opPathBounds f).sat = some dynamic ∧
      nonPushOpCount (compileForResourceAnalysis f) + dynamic ≤ 201 := by
  have est := c.estimated
  unfold maxSatisfactionOpCount at est
  cases h : (opPathBounds f).sat <;> simp [h] at est
  exact ⟨_, rfl, est ▸ c.opsBound⟩

end LeanMiniscript.Miniscript.Legacy
