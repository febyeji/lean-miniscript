import LeanMiniscript.Extraction.LegacyConjunctionProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Properties

/-- Track delimiters inside a skipped subprogram. An enclosing false
condition prevents either side of a nested ELSE from executing. -/
private def skipDelimiter (inner : List Bool) : ScriptElement → Option (List Bool)
  | .op .OP_IF | .op .OP_NOTIF => some (false :: inner)
  | .op .OP_ELSE => inner.head?.map (fun v => (!v) :: inner.tail)
  | .op .OP_ENDIF => inner.tail?
  | _ => some inner

private theorem ordinaryDelimiter {e : ScriptElement} (h : NonConditional e) (inner : List Bool) :
    skipDelimiter inner e = some inner := by
  cases e <;> try rfl
  rename_i op
  cases op <;> first | rfl | contradiction

private theorem delimitersBalanced {script} (h : BalancedControlFlow script) (cs : List Bool) :
    script.foldlM skipDelimiter cs = some cs := by
  induction h generalizing cs with
  | nil => rfl
  | atom h => simp [ordinaryDelimiter h]
  | _ => simp_all [List.foldlM_append, skipDelimiter, bind, Option.bind]

private theorem delimiter_cases {e : ScriptElement} (normal : ¬NonConditional e) :
    e = .op .OP_IF ∨ e = .op .OP_NOTIF ∨ e = .op .OP_ELSE ∨ e = .op .OP_ENDIF := by
  cases e <;> try exact (normal trivial).elim
  rename_i op
  cases op <;> simp_all [NonConditional]

private theorem inactiveStep (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (e : ScriptElement) (st : RuntimeState)
    (inner outer next : List Bool) (disabled : outer.all id = false)
    (step : skipDelimiter inner e = some next) (legal : e.isIllegalOpcode = false)
    (push : e.pushSize ≤ maxScriptElementSize) (room : st.stack.length + st.altStack.length ≤ maxStackSize)
    (fits : st.operationCount + e.executedOpCharge ≤ maxOpsPerScript) :
    runtimeStep o e {st with conditions := inner ++ outer} flags ctx =
      .ok {st with conditions := next ++ outer, operationCount := st.operationCount + e.executedOpCharge} := by
  have off : (inner ++ outer).all id = false := by rw [List.all_append, disabled, Bool.and_false]
  obtain ⟨_, _, rfl, charge⟩ := chargeOperations_inactive_executed (flags := flags) (ctx := ctx)
    (state := {st with conditions := inner ++ outer}) (by simp [base]) off fits
  let charged := {st with conditions := inner ++ outer, operationCount := st.operationCount + e.executedOpCharge}
  have oracle : o.forStep e charged flags ctx = .ok (o.oracleFor o.scriptCode) := by
    cases e <;> simp [ScriptCodeOracles.forStep, charged, off, removeSignatures, pure, Except.pure]
  have exec : executeRuntimeElement (o.oracleFor o.scriptCode) e charged flags ctx =
      .ok {charged with conditions := next ++ outer} := by
    by_cases normal : NonConditional e
    · rw [ordinaryDelimiter normal] at step
      cases step
      simp [RuntimeProjection.execute_ordinary e normal legal, charged, off, Nat.not_lt.mpr push,
        pure, Except.pure]
    · have mem : false ∈ outer := by simpa using disabled
      rcases delimiter_cases normal with rfl | rfl | rfl | rfl
      all_goals cases inner <;> simp [skipDelimiter] at step <;> subst next <;>
        simp [executeRuntimeElement, charged, mem, ScriptElement.pushSize, maxScriptElementSize,
          pure, Except.pure]
  simp only [runtimeStep, charge, bind, Except.bind]
  change (o.forStep e charged flags ctx).bind _ = _
  rw [oracle]
  change (executeRuntimeElement _ e charged flags ctx).bind checkRuntimeStack = _
  rw [exec]
  simp [Except.bind, checkRuntimeStack, charged, Nat.not_lt.mpr room]

private theorem skipWalk (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (script : Script) (st : RuntimeState)
    (inner outer final : List Bool) (disabled : outer.all id = false)
    (balanced : script.foldlM skipDelimiter inner = some final)
    (safe : ∀ e ∈ script, e.isIllegalOpcode = false ∧ e.pushSize ≤ maxScriptElementSize)
    (room : st.stack.length + st.altStack.length ≤ maxStackSize)
    (fits : st.operationCount + executedOpCount script ≤ maxOpsPerScript) :
    runSegment o flags ctx script {st with conditions := inner ++ outer} =
      .ok {st with conditions := final ++ outer, operationCount := st.operationCount + executedOpCount script} := by
  induction script generalizing inner st with
  | nil =>
    cases balanced
    simp [runSegment, executedOpCount]
  | cons e rest ih =>
    cases step : skipDelimiter inner e with
    | none => simp [List.foldlM_cons, step, bind, Option.bind] at balanced
    | some next =>
      rw [executedOpCount_cons] at fits ⊢
      have h := safe e (.head _)
      have one := inactiveStep o flags ctx base e st inner outer next disabled step h.1 h.2 room (by omega)
      rw [runSegment, one]
      have tail := ih {st with operationCount := st.operationCount + e.executedOpCharge}
        next (by simpa [List.foldlM_cons, step, bind, Option.bind] using balanced)
        (fun x m => safe x (.tail _ m)) room (by simp only; omega)
      simpa [Nat.add_assoc] using tail

/-- A skipped, balanced BASE branch preserves both stacks, validation weight
and the enclosing condition list. Every opcode is charged once, including
nested control flow and multisig opcodes. No multisig key charge is due. -/
theorem runSegment_inactive (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (script : Script) (balanced : BalancedControlFlow script)
    (st : RuntimeState) (disabled : st.conditions.all id = false)
    (safe : ∀ e ∈ script, e.isIllegalOpcode = false ∧ e.pushSize ≤ maxScriptElementSize)
    (room : st.stack.length + st.altStack.length ≤ maxStackSize)
    (fits : st.operationCount + executedOpCount script ≤ maxOpsPerScript) :
    runSegment o flags ctx script st = .ok {st with operationCount := st.operationCount + executedOpCount script} := by
  exact skipWalk o flags ctx base script st [] st.conditions [] disabled (delimitersBalanced balanced []) safe room fits

private theorem encodedMember {bytes pos script} (h : CoreTapscriptEncoding bytes pos script)
    {e : ScriptElement} (mem : e ∈ script) : ∃ i : CoreRawInstruction, i.Encodes e := by
  induction script generalizing pos with
  | nil => contradiction
  | cons a as ih =>
    cases read : readCoreRawInstruction bytes pos with
    | error => simp [CoreTapscriptEncoding, read] at h
    | ok i =>
      simp only [CoreTapscriptEncoding, read] at h
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨i, h.2.2.1⟩
      · exact ih h.2.2.2 tail

/-- Discharge skipped-branch legality and push limits from the serialization
of the entire parent. Its static op metric counts every visited opcode. -/
theorem compiled_inactive_segment {t f} (c : Compiled t f) (o : ScriptCodeOracles)
    (flags : ScriptFlags) (ctx : TxContext) (base : ctx.sigVersion = .base)
    (body : Script) (balanced : BalancedControlFlow body)
    (member : ∀ e ∈ body, e ∈ compileConcrete f) (st : RuntimeState)
    (off : st.conditions.all id = false) (room : st.stack.length + st.altStack.length ≤ 1000)
    (budget : st.operationCount + nonPushOpCount body ≤ 201) :
    runSegment o flags ctx body st = .ok {st with operationCount := st.operationCount + nonPushOpCount body} := by
  have push (e) (mem : e ∈ compileConcrete f) : e.pushSize ≤ maxScriptElementSize :=
    Nat.le_trans (compiled_push_bound c.allowed e mem) (by decide)
  have enc := CoreTapscriptEncoding.of_serializeScript _ _ (fun e mem => by
    have := compiled_push_bound c.allowed e mem; omega) c.serialized
  have shape (e) (mem : e ∈ body) :
      e.isIllegalOpcode = false ∧ e.executedOpCharge = (if isNonPushElement e then 1 else 0) := by
    obtain ⟨i, h⟩ := encodedMember enc (member e mem)
    cases e <;> first | exact ⟨rfl,rfl⟩ | contradiction
  have count : executedOpCount body = nonPushOpCount body := by
    rw [executedOpCount, nonPushOpCount_eq_map_sum]
    exact congrArg List.sum (List.map_congr_left fun e mem => (shape e mem).2)
  rw [← count] at budget ⊢
  exact runSegment_inactive o flags ctx base body balanced st off
    (fun e mem => ⟨(shape e mem).1, push e (member e mem)⟩) room budget

private abbrev atBranch (st : RuntimeState) (cs : List Bool) (n : Nat) : RuntimeState :=
  {st with conditions := cs, operationCount := st.operationCount + n}

/-- BASE accepts any selector bytes and consumes one item on NOTIF. -/
private theorem notifStep (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (st : RuntimeState) (top : ByteArray)
    (active : st.conditions.all id = true) (room : st.stack.length + st.altStack.length ≤ 1000)
    (budget : st.operationCount + 1 ≤ 201) :
    runSegment o flags ctx [.op .OP_NOTIF] {st with stack := top :: st.stack} =
      .ok (atBranch st ((!castToBool top) :: st.conditions) 1) := by
  simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, checkRuntimeStack, maxStackSize, maxScriptElementSize,
    maxOpsPerScript, minimalIfSatisfied, ScriptElement.branchChoice, base, active, Nat.not_lt.mpr budget,
    Nat.not_lt.mpr room, atBranch, bind, Except.bind, Except.map, pure, Except.pure]

private theorem elseStep (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (st : RuntimeState) (v : Bool)
    (room : st.stack.length + st.altStack.length ≤ 1000) (budget : st.operationCount + 1 ≤ 201) :
    runSegment o flags ctx [.op .OP_ELSE] {st with conditions := v :: st.conditions} =
      .ok (atBranch st ((!v) :: st.conditions) 1) := by
  cases v <;> simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, checkRuntimeStack, maxStackSize, maxScriptElementSize, maxOpsPerScript,
    base, Nat.not_lt.mpr budget, Nat.not_lt.mpr room, atBranch, bind, Except.bind, Except.map,
    pure, Except.pure]

private theorem endStep (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (st : RuntimeState) (v : Bool)
    (room : st.stack.length + st.altStack.length ≤ 1000) (budget : st.operationCount + 1 ≤ 201) :
    runSegment o flags ctx [.op .OP_ENDIF] {st with conditions := v :: st.conditions} =
      .ok (atBranch st st.conditions 1) := by
  cases v <;> simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
    ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
    ScriptElement.pushSize, checkRuntimeStack, maxStackSize, maxScriptElementSize, maxOpsPerScript,
    base, Nat.not_lt.mpr budget, Nat.not_lt.mpr room, atBranch, bind, Except.bind, Except.map,
    pure, Except.pure]

/-- Execute the selected child of a concrete BASE andor. The initial
conditional is NOTIF, so a true guard skips the third child before running
the second. A false guard runs the third child and skips the second after
ELSE. The incoming count, enclosing conditions and alternate stack belong
to the parent script. -/
theorem andor_segment {t root} (c : Compiled t root) (o : ScriptCodeOracles)
    (flags : ScriptFlags) (ctx : TxContext) (base : ctx.sigVersion = .base)
    (x y z : CoreFragment) (member : ∀ e ∈ compileConcrete (.andor x y z), e ∈ compileConcrete root)
    (initial guard out : RuntimeState) (top : ByteArray) (value : Bool) (truth : castToBool top = value)
    (first : runSegment o flags ctx (compileConcrete x) initial = .ok {guard with stack := top :: guard.stack})
    (active : guard.conditions.all id = true)
    (chosen : runSegment o flags ctx (compileConcrete (if value then y else z))
      {guard with conditions := true :: guard.conditions, operationCount := guard.operationCount +
        (if value then 2 + nonPushOpCount (compileConcrete z) else 1)} =
      .ok {out with conditions := true :: out.conditions})
    (guardRoom : guard.stack.length + guard.altStack.length ≤ 1000)
    (outRoom : out.stack.length + out.altStack.length ≤ 1000)
    (enterCost : guard.operationCount + (if value then 2 + nonPushOpCount (compileConcrete z) else 1) ≤ 201)
    (exitCost : out.operationCount + (if value then 1 else 2 + nonPushOpCount (compileConcrete y)) ≤ 201) :
    runSegment o flags ctx (compileConcrete (.andor x y z)) initial =
      .ok {out with operationCount := out.operationCount +
        (if value then 1 else 2 + nonPushOpCount (compileConcrete y))} := by
  change runSegment _ _ _ (compileConcrete x ++ [.op .OP_NOTIF] ++ compileConcrete z ++
    [.op .OP_ELSE] ++ compileConcrete y ++ [.op .OP_ENDIF]) _ = _
  simp only [runSegment_append, first, Except.bind]
  have yMem (e) (m : e ∈ compileConcrete y) := member e (by
    simp [compileConcrete, compileWithKeyHash] at m ⊢; tauto)
  have zMem (e) (m : e ∈ compileConcrete z) := member e (by
    simp [compileConcrete, compileWithKeyHash] at m ⊢; tauto)
  cases value <;> simp only [Bool.false_eq_true, ↓reduceIte] at chosen enterCost exitCost ⊢
  · have enter := notifStep o flags ctx base guard top active guardRoom enterCost
    rw [truth] at enter
    have toggle := elseStep o flags ctx base out true outRoom (by omega)
    let skipped := atBranch out (false :: out.conditions) 1
    have skip := compiled_inactive_segment c o flags ctx base _ (compileConcrete_balancedControlFlow y)
      yMem skipped (by rfl) outRoom (by change out.operationCount + 1 + _ ≤ 201; omega)
    let afterSkip := {out with operationCount := out.operationCount + 1 + nonPushOpCount (compileConcrete y)}
    have close := endStep o flags ctx base afterSkip false outRoom (by dsimp [afterSkip]; omega)
    simp only [atBranch, skipped, afterSkip, Bool.not_true, Bool.not_false] at enter toggle skip close
    have align : out.operationCount + 1 + nonPushOpCount (compileConcrete y) + 1 =
        out.operationCount + (2 + nonPushOpCount (compileConcrete y)) := by omega
    simp only [enter, chosen, toggle, skip, close, align]
  · have enter := notifStep o flags ctx base guard top active guardRoom (by omega)
    rw [truth] at enter
    let skipped := atBranch guard (false :: guard.conditions) 1
    have skip := compiled_inactive_segment c o flags ctx base _ (compileConcrete_balancedControlFlow z)
      zMem skipped (by rfl) guardRoom (by change guard.operationCount + 1 + _ ≤ 201; omega)
    let afterSkip := {guard with operationCount := guard.operationCount + 1 + nonPushOpCount (compileConcrete z)}
    have toggle := elseStep o flags ctx base afterSkip false guardRoom (by dsimp [afterSkip]; omega)
    have close := endStep o flags ctx base out true outRoom exitCost
    simp only [atBranch, skipped, afterSkip, Bool.not_true, Bool.not_false] at enter toggle skip close
    have align : guard.operationCount + 1 + nonPushOpCount (compileConcrete z) + 1 =
        guard.operationCount + (2 + nonPushOpCount (compileConcrete z)) := by omega
    simp only [enter, skip, toggle, align, chosen, close]

private def guardCode (keep : Bool) : Script :=
  if keep then [.op .OP_IFDUP, .op .OP_NOTIF] else [.op .OP_NOTIF]

private theorem guardStep (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (keep : Bool) (st : RuntimeState) (top : ByteArray)
    (active : st.conditions.all id = true)
    (room : st.stack.length + st.altStack.length + (if keep then 2 else 0) ≤ 1000)
    (budget : st.operationCount + (if keep then 2 else 1) ≤ 201) :
    runSegment o flags ctx (guardCode keep) {st with stack := top :: st.stack} =
      .ok {st with conditions := (!castToBool top) :: st.conditions,
                   stack := if keep && castToBool top then top :: st.stack else st.stack,
                   operationCount := st.operationCount + (if keep then 2 else 1)} := by
  cases keep with
  | false => exact notifStep o flags ctx base st top active (by simpa using room) budget
  | true =>
    have dup : runtimeStep o (.op .OP_IFDUP) {st with stack := top :: st.stack} flags ctx =
        .ok {st with stack := top :: (if castToBool top then top :: st.stack else st.stack),
                     operationCount := st.operationCount + 1} := by
      cases truth : castToBool top <;>
        simp [runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
          ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction,
          executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags, prepareValidationWeight,
          evaluate, checkRuntimeStack, maxStackSize, maxScriptElementSize, maxOpsPerScript, base,
          active, truth, show ¬201 < st.operationCount + 1 by simp at budget; omega,
          show ¬1000 < st.stack.length + 1 + st.altStack.length by simp at room; omega,
          show ¬1000 < st.stack.length + 1 + 1 + st.altStack.length by simp at room; omega,
          bind, Except.bind, Except.map, pure, Except.pure]
    change runSegment _ _ _ (.op .OP_IFDUP :: [.op .OP_NOTIF]) _ = _
    rw [runSegment, dup]
    let afterDup := {st with stack := if castToBool top then top :: st.stack else st.stack,
                             operationCount := st.operationCount + 1}
    apply (notifStep o flags ctx base afterDup top active ?_ budget).trans
    · simp [afterDup, atBranch]
    · dsimp [afterDup]
      cases castToBool top <;> simp_all <;> omega

/-- A truthy guard of or_c or or_d skips the complete right child. or_d
preserves the guard's actual stack element as the result of the fragment. -/
theorem shortCircuit_left_segment {t root} (c : Compiled t root) (o : ScriptCodeOracles)
    (flags : ScriptFlags) (ctx : TxContext) (base : ctx.sigVersion = .base) (keep : Bool)
    (x y : CoreFragment) (member : ∀ e ∈ compileConcrete y, e ∈ compileConcrete root)
    (initial guard : RuntimeState) (top : ByteArray) (truth : castToBool top = true)
    (first : runSegment o flags ctx (compileConcrete x) initial = .ok {guard with stack := top :: guard.stack})
    (active : guard.conditions.all id = true)
    (room : guard.stack.length + guard.altStack.length + (if keep then 2 else 0) ≤ 1000)
    (budget : guard.operationCount + (if keep then 2 else 1) + nonPushOpCount (compileConcrete y) + 1 ≤ 201) :
    runSegment o flags ctx (compileConcrete (if keep then .or_d x y else .or_c x y)) initial =
      .ok {guard with stack := if keep then top :: guard.stack else guard.stack,
                      operationCount := guard.operationCount + (if keep then 2 else 1) + nonPushOpCount (compileConcrete y) + 1} := by
  have layout : compileConcrete (if keep then .or_d x y else .or_c x y) =
      compileConcrete x ++ guardCode keep ++ compileConcrete y ++ [.op .OP_ENDIF] := by cases keep <;> rfl
  have enter := guardStep o flags ctx base keep guard top active room (by omega)
  simp only [truth, Bool.not_true, Bool.and_true] at enter
  let saved := {guard with stack := if keep then top :: guard.stack else guard.stack,
                           operationCount := guard.operationCount + (if keep then 2 else 1)}
  have remaining : saved.stack.length + saved.altStack.length ≤ 1000 := by
    cases keep <;> simp_all [saved]
    omega
  have skip := compiled_inactive_segment c o flags ctx base _ (compileConcrete_balancedControlFlow y)
    member {saved with conditions := false :: saved.conditions} (by rfl) remaining
    (by change guard.operationCount + _ + _ ≤ 201; omega)
  let done_ := {saved with operationCount := saved.operationCount + nonPushOpCount (compileConcrete y)}
  have close := endStep o flags ctx base done_ false remaining (by change guard.operationCount + _ + _ + 1 ≤ 201; omega)
  dsimp only [saved, done_, atBranch] at skip close
  rw [layout]
  simp only [runSegment_append, first, enter, skip, close, Except.bind]

/-- On a false guard the right child runs with its own arguments at the top
of the main stack. A successful active child exits through ENDIF. -/
theorem shortCircuit_right_segment (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (base : ctx.sigVersion = .base) (keep : Bool) (x y : CoreFragment)
    (initial guard out : RuntimeState) (top : ByteArray) (truth : castToBool top = false)
    (first : runSegment o flags ctx (compileConcrete x) initial = .ok {guard with stack := top :: guard.stack})
    (active : guard.conditions.all id = true)
    (chosen : runSegment o flags ctx (compileConcrete y)
      {guard with conditions := true :: guard.conditions, operationCount := guard.operationCount + (if keep then 2 else 1)} =
      .ok {out with conditions := true :: out.conditions})
    (guardRoom : guard.stack.length + guard.altStack.length + (if keep then 2 else 0) ≤ 1000)
    (outRoom : out.stack.length + out.altStack.length ≤ 1000)
    (enterCost : guard.operationCount + (if keep then 2 else 1) ≤ 201) (exitCost : out.operationCount + 1 ≤ 201) :
    runSegment o flags ctx (compileConcrete (if keep then .or_d x y else .or_c x y)) initial =
      .ok {out with operationCount := out.operationCount + 1} := by
  have layout : compileConcrete (if keep then .or_d x y else .or_c x y) =
      compileConcrete x ++ guardCode keep ++ compileConcrete y ++ [.op .OP_ENDIF] := by cases keep <;> rfl
  have enter := guardStep o flags ctx base keep guard top active guardRoom enterCost
  simp only [truth, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at enter
  have close := endStep o flags ctx base out true outRoom exitCost
  dsimp only [atBranch] at close
  rw [layout]
  simp only [runSegment_append, first, enter, chosen, close, Except.bind]

private theorem endif_stack {o flags ctx st out} (base : ctx.sigVersion = .base)
    (ok : runSegment o flags ctx [.op .OP_ENDIF] st = .ok out) : st.stack = out.stack := by
  cases h : st.conditions with
  | nil =>
    by_cases limit : 201 < st.operationCount + 1 <;>
      simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
        ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
        ScriptElement.pushSize, maxScriptElementSize, maxOpsPerScript, base, h, limit,
        bind, Except.bind, Except.map, pure, Except.pure] at ok
  | cons b bs =>
    by_cases limit : 201 < st.operationCount + 1 <;> by_cases full : 1000 < st.stack.length + st.altStack.length <;>
      simp [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
        ScriptCodeOracles.forStep, instructionSignatures, removeSignatures, runtimeInstruction, executeRuntimeElement,
        ScriptElement.pushSize, maxScriptElementSize, maxOpsPerScript, checkRuntimeStack, maxStackSize,
        base, h, limit, full, bind, Except.bind, Except.map, pure, Except.pure] at ok
    subst out
    rfl

/-- If a canonical competitor passes a false guard, success of the parent
exhibits a successful right child with the same output stack. -/
theorem shortCircuit_right_of_ok {o flags ctx} (base : ctx.sigVersion = .base) (keep : Bool)
    (x y : CoreFragment) (initial guard out : RuntimeState) (top : ByteArray) (truth : castToBool top = false)
    (first : runSegment o flags ctx (compileConcrete x) initial = .ok {guard with stack := top :: guard.stack})
    (active : guard.conditions.all id = true)
    (room : guard.stack.length + guard.altStack.length + (if keep then 2 else 0) ≤ 1000)
    (fits : guard.operationCount + (if keep then 2 else 1) ≤ 201)
    (ok : runSegment o flags ctx (compileConcrete (if keep then .or_d x y else .or_c x y)) initial = .ok out) :
    ∃ afterChild, runSegment o flags ctx (compileConcrete y)
        {guard with conditions := true :: guard.conditions, operationCount := guard.operationCount + (if keep then 2 else 1)} =
        .ok afterChild ∧ afterChild.stack = out.stack := by
  have layout : compileConcrete (if keep then .or_d x y else .or_c x y) =
      compileConcrete x ++ guardCode keep ++ compileConcrete y ++ [.op .OP_ENDIF] := by cases keep <;> rfl
  have enter := guardStep o flags ctx base keep guard top active room fits
  simp only [truth, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at enter
  rw [layout] at ok
  simp only [runSegment_append, first, enter, Except.bind] at ok
  split at ok
  · contradiction
  · exact ⟨_, by assumption, endif_stack base ok⟩

/-- A supplied signature for the left PK spends or_d(pk(K),Y) using a
single argument, for every right child accepted by the legacy compiler.
The right program contributes its static opcodes, including skipped nested
multisignatures. No material from Y is required by its execution. -/
theorem orD_pk_left_verdict {t k y} (s : Spend t (.or_d (.c (.pk_k k)) y))
    (run : Run s) (key : CoreKeyPathChecker) (sig : ByteArray)
    (selected : s.env.signatureFor k = some sig) (fr : s.Framed [sig]) :
    s.verdict key [sig] = .ok () := by
  let initial : RuntimeState := {stack := [sig], altStack := [], weight := 0}
  let guard : RuntimeState := {stack := [], altStack := [], weight := 0, operationCount := 1}
  have allowed := (Bool.and_eq_true_iff.mp s.compiled.allowed).1
  have first := generated_pk_segment s run k (by simp [CoreFragment.keys]) allowed true sig selected [] 0 (by decide) (by decide)
  obtain ⟨_, _, limit⟩ := consensus_satisfaction_op_bound s.compiled
  rw [← nonPushOpCount_compileForResourceAnalysis, ← nonPushOpCount_compileConcrete] at limit
  change nonPushOpCount (([.pushData k.bytes, .op .OP_CHECKSIG] ++ [.op .OP_IFDUP, .op .OP_NOTIF] ++
    compileConcrete y) ++ [.op .OP_ENDIF]) + _ ≤ 201 at limit
  simp only [nonPushOpCount_eq_map_sum, List.map_append, List.sum_append] at limit
  rw [← nonPushOpCount_eq_map_sum (compileConcrete y)] at limit
  simp [isNonPushElement] at limit
  have result := shortCircuit_left_segment s.compiled ⟨s.oracles .base, s.compiled.bytes⟩
    s.flags.script s.context rfl true (.c (.pk_k k)) y (fun e m => by
      simp [compileConcrete, compileWithKeyHash] at m ⊢; tauto)
    initial guard trueElement rfl first rfl (by decide)
    (by change 1 + 2 + nonPushOpCount (compileConcrete y) + 1 ≤ 201; omega)
  rw [compiled_segment_verdict s key [sig] fr run.p2sh, ← TransactionOracleTrace.family_eq_spec]
  change (((runSegment _ _ _ (compileConcrete (.or_d (.c (.pk_k k)) y)) initial).bind finishSegment).bind _) = _
  change runSegment _ _ _ (compileConcrete (.or_d (.c (.pk_k k)) y)) initial = _ at result
  rw [result]
  simp [finishSegment, stackVerdict, requireTruthy, guard, bind, Except.bind]
  rfl

end LeanMiniscript.Miniscript.Legacy
