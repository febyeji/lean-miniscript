import LeanMiniscript.Extraction.LegacyBranchExecutionProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- A BASE segment replaces a top-first input by its output, preserving the
parent's stack suffix, altstack, open conditions and signing script. The
opcode charge is exact and the combined stack peak is an upper bound above
the protected stacks. Both quantities may depend on the selected row. -/
def BaseFrame {t root} (s : Spend t root) (code : Script) (input output : Stack)
    (ops peak : Nat) : Prop :=
  ∀ st : RuntimeState, st.conditions.all id = true →
    st.stack.length + st.altStack.length + peak ≤ 1000 → st.operationCount + ops ≤ 201 →
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context code
        {st with stack := input ++ st.stack} =
      .ok {st with stack := output ++ st.stack, operationCount := st.operationCount + ops}

/-- Static opcode charge, including instructions visited in inactive branches. -/
abbrev staticOpCount (f : CoreFragment) := nonPushOpCount (compileConcrete f)

theorem nonPushOpCount_append (a b : Script) :
    nonPushOpCount (a ++ b) = nonPushOpCount a + nonPushOpCount b := by
  simp [nonPushOpCount_eq_map_sum]

namespace BaseFrame

variable {t : Target} {root : CoreFragment} {s : Spend t root}

theorem weakenPeak {code a b ops p q} (h : BaseFrame s code a b ops p) (bound : p ≤ q) :
    BaseFrame s code a b ops q := fun st active room fits => h st active (by omega) fits

theorem suffix {code a b ops peak} (h : BaseFrame s code a b ops peak) (tail : Stack) :
    BaseFrame s code (a ++ tail) (b ++ tail) ops (peak + tail.length) := by
  intro st active room fits
  simpa [List.append_assoc] using h {st with stack := tail ++ st.stack} active (by simp; omega) fits

theorem append {x y a b c ox oy px py} (left : BaseFrame s x a b ox px)
    (right : BaseFrame s y b c oy py) : BaseFrame s (x ++ y) a c (ox + oy) (max px py) := by
  intro st active room fits
  have l := left st active (by omega) (by omega)
  have r := right {st with operationCount := st.operationCount + ox} active (by dsimp; omega) (by dsimp; omega)
  rw [runSegment_append, l]
  simpa [Except.bind, Nat.add_assoc] using r

theorem andV {x y u v out ox oy px py} (left : BaseFrame s (compileConcrete x) u [] ox px)
    (right : BaseFrame s (compileConcrete y) v out oy py) :
    BaseFrame s (compileConcrete (.and_v x y)) (u ++ v) out (ox + oy) (max (px + v.length) py) :=
  (left.suffix v).append right

/-- The guard and selected child may have different arities, stack peaks
and dynamic multisig costs. The inactive child contributes its static count. -/
theorem andor {x y z u v out ox oy px py top} (value : Bool)
    (member : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (truth : castToBool top = value)
    (left : BaseFrame s (compileConcrete x) u [top] ox px)
    (chosen : BaseFrame s (compileConcrete (if value then y else z)) v out oy py) :
    BaseFrame s (compileConcrete (.andor x y z)) (u ++ v) out
      (ox + oy + (if value then staticOpCount z else staticOpCount y) + 3)
      (max (px + v.length) (max py out.length)) := by
  intro st active room fits
  let guard := {st with stack := v ++ st.stack, operationCount := st.operationCount + ox}
  let enter := if value then 2 + staticOpCount z else 1
  let outState := {st with stack := out ++ st.stack, operationCount := st.operationCount + ox + enter + oy}
  have first := left {st with stack := v ++ st.stack} active (by simp; omega) (by dsimp; omega)
  have selected := chosen {st with conditions := true :: st.conditions, operationCount := st.operationCount + ox + enter} (by simpa using active) (by dsimp; omega)
    (by dsimp [enter]; cases value <;> simp_all <;> omega)
  have result := andor_segment s.compiled ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context rfl
    x y z member {st with stack := (u ++ v) ++ st.stack} guard outState top value truth
    (by simpa [guard, List.append_assoc] using first) active selected
    (by simp [guard]; omega) (by simp [outState]; omega)
    (by dsimp [guard]; cases value <;> simp_all [staticOpCount] <;> omega)
    (by dsimp [outState, enter]; cases value <;> simp_all [staticOpCount] <;> omega)
  rw [result]
  congr 2
  dsimp [outState, enter, staticOpCount]
  cases value <;> simp <;> omega

/-- A truthy guard skips the right program. IFDUP preserves the original
guard bytes in or_d. In or_c the V fragment leaves no output. -/
theorem shortLeft {x y u ox px top} (keep : Bool)
    (member : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root) (truth : castToBool top = true)
    (left : BaseFrame s (compileConcrete x) u [top] ox px) :
    BaseFrame s (compileConcrete (if keep then .or_d x y else .or_c x y)) u
      (if keep then [top] else []) (ox + (if keep then 2 else 1) + staticOpCount y + 1)
      (max px (if keep then 2 else 0)) := by
  intro st active room fits
  have h := shortCircuit_left_segment s.compiled ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context rfl
    keep x y member {st with stack := u ++ st.stack} {st with operationCount := st.operationCount + ox}
    top truth (left st active (by omega) (by omega)) active (by dsimp; omega) (by dsimp [staticOpCount] at fits ⊢; omega)
  cases keep <;> simpa [Nat.add_assoc] using h

theorem shortRight {x y u v out ox oy px py top} (keep : Bool) (truth : castToBool top = false)
    (left : BaseFrame s (compileConcrete x) u [top] ox px)
    (right : BaseFrame s (compileConcrete y) v out oy py) :
    BaseFrame s (compileConcrete (if keep then .or_d x y else .or_c x y)) (u ++ v) out
      (ox + (if keep then 2 else 1) + oy + 1)
      (max (max px (if keep then 2 else 0) + v.length) (max py out.length)) := by
  intro st active room fits
  let guard := {st with stack := v ++ st.stack, operationCount := st.operationCount + ox}
  let outState := {st with stack := out ++ st.stack, operationCount := st.operationCount + ox + (if keep then 2 else 1) + oy}
  have l := left {st with stack := v ++ st.stack} active (by simp; omega) (by dsimp; omega)
  have r := right {st with conditions := true :: st.conditions, operationCount := st.operationCount + ox + (if keep then 2 else 1)} (by simpa using active)
    (by dsimp; omega) (by dsimp; omega)
  have h := shortCircuit_right_segment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context rfl
    keep x y {st with stack := (u ++ v) ++ st.stack} guard outState top truth
    (by simpa [List.append_assoc, guard] using l) active r
    (by simp [guard]; omega) (by simp [outState]; omega) (by dsimp [guard]; omega)
    (by dsimp [outState]; omega)
  simpa [outState, Nat.add_assoc] using h

end BaseFrame

/-- Generated rows for programs whose executed opcodes have unit charge
irrespective of the selected branch. B returns a canonical Boolean and V
consumes its inputs. The bound includes protected witness frames when rows
are composed. -/
def StaticRows {t root} (s : Spend t root) (f : CoreFragment) (returnsBool : Bool) : Prop :=
  ∀ sat : Bool, ∀ w, (if sat then satisfy f s.env else dissatisfy f s.env) = some w →
    let ops := staticOpCount f
    w.length ≤ ops ∧ BaseFrame s (compileConcrete f) w.reverse
      (if returnsBool then [boolToElement sat] else []) ops (2 * ops)

abbrev generatedRow (env : SatEnv) (f : CoreFragment) (sat : Bool) :=
  if sat then satisfy f env else dissatisfy f env
abbrev branchOutput (returns sat : Bool) : Stack := if returns then [boolToElement sat] else []

abbrev projectedDynamicOps (f : CoreFragment) (sat : Bool) :=
  if sat then (opPathBounds f).sat else (opPathBounds f).dsat

/-- Restrict a generator projection to the item sizes supplied by the
enclosing scriptSig. Unrestricted segment proofs use the raw projection. -/
def RowSelection (framed : Bool) (w : Witness) (generated : Prop) : Prop :=
  if framed then generated ∧ w.ItemsBounded else generated

@[simp] theorem rowSelection_false {w p} : RowSelection false w p ↔ p := Iff.rfl

theorem rowSelection_iff {framed w p} :
    RowSelection framed w p ↔ p ∧ (framed = true → Witness.ItemsBounded w) := by
  cases framed <;> simp [RowSelection]

theorem RowSelection.generated {framed w p} (h : RowSelection framed w p) : p :=
  (rowSelection_iff.mp h).1

theorem RowSelection.reuse {framed w p q} (h : RowSelection framed w p) (hit : q) :
    RowSelection framed w q := rowSelection_iff.mpr ⟨hit, (rowSelection_iff.mp h).2⟩

theorem RowSelection.first {framed u v p q} (h : RowSelection framed (Witness.combine u v) p) (hit : q) :
    RowSelection framed u q :=
  rowSelection_iff.mpr ⟨hit, fun b => (Witness.ItemsBounded.append.mp ((rowSelection_iff.mp h).2 b)).2⟩

theorem RowSelection.second {framed u v p q} (h : RowSelection framed (Witness.combine u v) p) (hit : q) :
    RowSelection framed v q :=
  rowSelection_iff.mpr ⟨hit, fun b => (Witness.ItemsBounded.append.mp ((rowSelection_iff.mp h).2 b)).1⟩

/-- A generated B or V row pays the static cost plus the keys of the active
multisig checks. Its projected compiler path bounds this extra charge. -/
def DynamicRows {t root} (s : Spend t root) (f : CoreFragment) (returns : Bool) (framed : Bool := false) : Prop :=
  ∀ sat : Bool, ∀ w, RowSelection framed w (generatedRow s.env f sat = some w) →
    ∃ extra, dynamicChargeBound (projectedDynamicOps f sat) extra ∧
      let ops := staticOpCount f + extra
      w.length ≤ ops ∧ BaseFrame s (compileConcrete f) w.reverse (branchOutput returns sat) ops (3 * ops + 1)

end LeanMiniscript.Miniscript.Legacy
