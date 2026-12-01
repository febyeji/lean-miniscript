import LeanMiniscript.Extraction.LegacyVerifyFrameProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

variable {t : Target} {root : CoreFragment}

/-- A K child leaves the reached key above its pending signature. The
signature is part of the generated input even before c: consumes it. -/
def KeyRows (s : Spend t root) (f : CoreFragment) (framed : Bool := false) : Prop :=
  ∀ sat : Bool, ∀ w, RowSelection framed w (generatedRow s.env f sat = some w) →
    ∃ k sig extra, k ∈ root.keys ∧ (if sat then s.env.signatureFor k = some sig else sig = falseElement) ∧
      dynamicChargeBound (projectedDynamicOps f sat) extra ∧
      let ops := staticOpCount f + extra
      w.length ≤ ops + 1 ∧ BaseFrame s (compileConcrete f) w.reverse [k.bytes, sig] ops (3 * ops + 2)

theorem KeyRows.atom (s : Spend t root) (hash : Bool) (k : PubKey) (mem : k ∈ root.keys)
    (valid : KeyEncoding.validatePublicKey k.bytes = true) : KeyRows s (if hash then .pk_h k else .pk_k k) := by
  intro sat w gen
  obtain ⟨sig, rfl, sel⟩ : ∃ sig, w = (sig :: (if hash then [k.bytes] else [])) ∧
      (if sat then s.env.signatureFor k = some sig else sig = falseElement) := by
    cases hash <;> cases sat <;> cases h : s.env.signatureFor k <;> simp_all [generatedRow, List.singleton]
  refine ⟨k, sig, 0, mem, sel, ⟨0, ?_, Nat.le_refl _⟩, ?_⟩
  · cases hash <;> cases sat <;> rfl
  · cases hash with
    | false =>
      have small := compiled_push_bound (f := .pk_k k) valid (.pushData k.bytes) (.head _)
      change k.bytes.size ≤ 65 at small
      exact ⟨by change 1 ≤ 1; decide, ((BaseFrame.push s k.bytes (by omega)).suffix [sig])⟩
    | true => exact ⟨by change 2 ≤ 4; decide, ((BaseFrame.keyHash s k).suffix [sig]).weakenPeak (by change 4 ≤ 11; decide)⟩

/-- CHECKSIG consumes the key actually selected by the child, under the
whole spend's BASE signature-deletion and encoding checks. -/
theorem KeyRows.check {framed : Bool} {s : Spend t root} {x} (run : Run s) (child : KeyRows s x framed) : DynamicRows s (.c x) true framed := by
  intro sat w gen
  have row : generatedRow s.env x sat = some w := by cases sat <;> exact gen.generated
  obtain ⟨k, sig, d, mem, selected, charge, len, frame⟩ := child sat w (gen.reuse row)
  have result := frame.append (BaseFrame.checkSig s run k mem sig sat selected false (by simp))
  have cost : staticOpCount (.c x) = staticOpCount x + 1 := nonPushOpCount_append _ [.op .OP_CHECKSIG]
  refine ⟨d, charge, ?_⟩
  dsimp only
  rw [cost, Nat.add_right_comm]
  exact ⟨len, result.weakenPeak (by omega)⟩

theorem KeyRows.andV {framed : Bool} {s : Spend t root} {x y} (left : DynamicRows s x false framed) (right : KeyRows s y framed) :
    KeyRows s (.and_v x y) framed := by
  intro sat w gen
  obtain ⟨u, v, hu, hv, rfl⟩ := andVRows sat gen.generated
  obtain ⟨dx, bx, lu, hx⟩ := left true u (gen.first hu)
  obtain ⟨k, sig, dy, mem, selected, by', lv, hy⟩ := right sat v (gen.second hv)
  refine ⟨k, sig, dx + dy, mem, selected, ?_, ?_⟩
  · cases sat <;> exact dynamicChargeBound_sequential bx by'
  · dsimp only
    rw [show staticOpCount (.and_v x y) = staticOpCount x + staticOpCount y from nonPushOpCount_append _ _]
    rw [show staticOpCount x + staticOpCount y + (dx + dy) = (staticOpCount x + dx) + (staticOpCount y + dy) by omega]
    simp only [Witness.combine, List.reverse_append, List.length_append]
    exact ⟨by omega, (hx.andV hy).weakenPeak (by simp; omega)⟩

theorem KeyRows.andor {framed : Bool} {s : Spend t root} {x y z}
    (members : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (guard : DynamicRows s x true framed) (left : KeyRows s y framed) (right : KeyRows s z framed) :
    KeyRows s (.andor x y z) framed := by
  intro sat w gen
  obtain ⟨bit, u, v, hu, hv, rfl⟩ := andorRows sat gen.generated
  obtain ⟨dx, bx, lu, hx⟩ := guard bit u (gen.first hu)
  have child : KeyRows s (if bit then y else z) framed := by cases bit <;> assumption
  obtain ⟨k, sig, dy, mem, selected, by', lv, hy⟩ := child sat v (gen.second hv)
  have step := BaseFrame.andor bit members (show castToBool (boolToElement bit) = bit by cases bit <;> rfl) hx hy
  refine ⟨k, sig, dx + dy, mem, selected, ?_, ?_⟩
  · cases bit <;> cases sat <;>
      first | exact dynamicChargeBound_choiceLeft (dynamicChargeBound_sequential bx by')
            | exact dynamicChargeBound_choiceRight (dynamicChargeBound_sequential bx by')
  · dsimp only
    rw [andorCount]
    simp only [Witness.combine, List.reverse_append, List.length_append, List.length_reverse, List.length_cons, List.length_nil] at *
    cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> refine ⟨by omega, ?_⟩
    all_goals
      convert step.weakenPeak (q := 3 * (staticOpCount x + staticOpCount y + staticOpCount z + 3 + (dx + dy)) + 2)
        (by omega) using 1
      dsimp only [staticOpCount]
      omega

end LeanMiniscript.Miniscript.Legacy
