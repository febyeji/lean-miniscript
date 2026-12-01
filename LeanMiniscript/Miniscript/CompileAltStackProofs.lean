import LeanMiniscript.Miniscript.TypeSoundnessProofs.SuccessShapes

namespace LeanMiniscript.Miniscript

open LeanMiniscript.Script

/-!
# Alternate-stack independence of compiled Miniscript

Successful compiled execution preserves the incoming alternate stack and
permits replacing it without changing the main-stack result. The proof follows
the existing BIP 379 compilation relation, including threshold child lists and
optimized VERIFY. The guarantee applies to raw fragments.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-- Successful main-stack behavior is independent of the complete incoming
alternate stack; the final alternate stack is that same incoming stack. -/
def AltStackIndependent [PrimitiveModel] (script : Script) : Prop :=
  ∀ (input alt output outAlt : Stack) (flags : ScriptFlags) (ctx : TxContext),
    Eval script input alt flags ctx (.success output outAlt) →
    outAlt = alt ∧ ∀ replacement : Stack,
      Eval script input replacement flags ctx (.success output replacement)

private def AltFreeAtom (element : ScriptElement) : Prop :=
  NonConditional element ∧ element ≠ .op .OP_TOALTSTACK ∧ element ≠ .op .OP_FROMALTSTACK

private def branchOpcode (negative : Bool) : Opcode := if negative then .OP_NOTIF else .OP_IF

section

variable [PrimitiveModel]

private theorem alt_nil : AltStackIndependent [] := by
  intro input alt output outAlt flags ctx run
  cases run
  exact ⟨rfl, fun _ => Eval.done⟩

private theorem alt_atom {element : ScriptElement} (safe : AltFreeAtom element) :
    AltStackIndependent [element] := by
  intro input alt output outAlt flags ctx run
  generalize resultEq : ExecResult.success output outAlt = result at run
  cases run <;> simp_all [AltFreeAtom, NonConditional] <;> try grind [Eval]
  case within =>
    rename_i upperBytes lowerBytes valueBytes upper lower value rest decoded final
    cases resultEq
    cases final
    exact ⟨rfl, fun replacement => by
      simpa using Eval.within upperBytes lowerBytes valueBytes upper lower value
        rest replacement [] flags ctx _ decoded Eval.done⟩

private theorem alt_append {left right : Script}
    (balanced : BalancedControlFlow left) (leftSafe : AltStackIndependent left)
    (rightSafe : AltStackIndependent right) :
    AltStackIndependent (left ++ right) := by
  intro input alt output outAlt flags ctx run
  obtain ⟨mid, midAlt, runL, runR⟩ := LeanMiniscript.Miniscript.Eval.splitBalancedAppend_success balanced run
  obtain ⟨rfl, changeL⟩ := leftSafe _ _ _ _ _ _ runL
  obtain ⟨rfl, changeR⟩ := rightSafe _ _ _ _ _ _ runR
  exact ⟨rfl, fun replacement => Eval.append (changeL replacement) (changeR replacement)⟩

private theorem alt_conditional {script : Script} {frame : ConditionalFrame}
    (negative : Bool) (split : splitConditional script = some frame)
    (selectedSafe : ∀ chosen, AltStackIndependent (frame.select chosen)) :
    AltStackIndependent (.op (branchOpcode negative) :: script) := by
  intro input alt output outAlt flags ctx run
  cases negative
  · change Eval (.op .OP_IF :: script) _ _ _ _ _ at run
    generalize resultEq : ExecResult.success output outAlt = result at run
    cases run <;> try { simp_all only [Opcode.isUpgradeableNop, Bool.false_eq_true]; done }
    case if_execute =>
      rename_i selector rest actual splitActual minimal selected
      cases resultEq
      rw [split] at splitActual
      cases splitActual
      obtain ⟨eq, transfer⟩ := selectedSafe (castToBool selector) _ _ _ _ _ _ selected
      exact ⟨eq, fun replacement => Eval.if_execute selector rest replacement script frame flags ctx _
        split minimal (transfer replacement)⟩
    case if_unbalanced =>
      rename_i selector rest selectedResult splitNone minimal selected
      rw [split] at splitNone
      contradiction
    all_goals cases resultEq
  · change Eval (.op .OP_NOTIF :: script) _ _ _ _ _ at run
    generalize resultEq : ExecResult.success output outAlt = result at run
    cases run <;> try { simp_all only [Opcode.isUpgradeableNop, Bool.false_eq_true]; done }
    case notif_execute =>
      rename_i selector rest actual splitActual minimal selected
      cases resultEq
      rw [split] at splitActual
      cases splitActual
      obtain ⟨eq, transfer⟩ := selectedSafe (!castToBool selector) _ _ _ _ _ _ selected
      exact ⟨eq, fun replacement => Eval.notif_execute selector rest replacement script frame flags ctx _
        split minimal (transfer replacement)⟩
    case notif_unbalanced =>
      rename_i selector rest selectedResult splitNone minimal selected
      rw [split] at splitNone
      contradiction
    all_goals cases resultEq

private theorem alt_single {body : Script} (negative : Bool)
    (balanced : BalancedControlFlow body) (safe : AltStackIndependent body) :
    AltStackIndependent ([.op (branchOpcode negative)] ++ body ++ [.op .OP_ENDIF]) := by
  apply alt_conditional negative
    (frame := { branches := [body], after := [] })
    (by simpa using splitConditional_balanced_ifThen balanced (suffix := []))
  intro chosen
  cases chosen
  · simpa [ConditionalFrame.select, selectConditionalBranches] using alt_nil
  · simpa [ConditionalFrame.select, selectConditionalBranches] using safe

private theorem alt_branch {left right : Script} (negative : Bool)
    (leftBalanced : BalancedControlFlow left) (rightBalanced : BalancedControlFlow right)
    (leftSafe : AltStackIndependent left) (rightSafe : AltStackIndependent right) :
    AltStackIndependent ([.op (branchOpcode negative)] ++ left ++ [.op .OP_ELSE] ++ right ++ [.op .OP_ENDIF]) := by
  apply alt_conditional negative
    (frame := { branches := [left, right], after := [] })
    (by simpa using splitConditional_balanced_ifElse leftBalanced rightBalanced (suffix := []))
  intro chosen
  cases chosen
  · simpa [ConditionalFrame.select, selectConditionalBranches] using rightSafe
  · simpa [ConditionalFrame.select, selectConditionalBranches] using leftSafe

private theorem alt_scope {body : Script} (balanced : BalancedControlFlow body) (safe : AltStackIndependent body) :
    AltStackIndependent ([.op .OP_TOALTSTACK] ++ body ++ [.op .OP_FROMALTSTACK]) := by
  intro input alt output outAlt flags ctx run
  have combined : Eval (.op .OP_TOALTSTACK :: (body ++ [.op .OP_FROMALTSTACK]))
      input alt flags ctx (.success output outAlt) := by simpa [List.append_assoc] using run
  generalize resultEq : ExecResult.success output outAlt = result at combined
  cases combined <;> try { simp_all only [Opcode.isUpgradeableNop, Bool.false_eq_true]; done }
  case toAltStack =>
    rename_i saved tail next
    cases resultEq
    obtain ⟨mid, midAlt, runBody, restore⟩ :=
      LeanMiniscript.Miniscript.Eval.splitBalancedAppend_success balanced next
    obtain ⟨rfl, transfer⟩ := safe _ _ _ _ _ _ runBody
    have canonical : Eval [.op .OP_FROMALTSTACK] mid (saved :: alt) flags ctx
        (.success (saved :: mid) alt) := Eval.fromAltStackNext Eval.done
    have eq := Eval.result_unique restore canonical
    cases eq
    refine ⟨rfl, fun replacement => ?_⟩
    apply Eval.toAltStackNext
    exact Eval.append (transfer (saved :: replacement)) (Eval.fromAltStackNext Eval.done)
  all_goals cases resultEq

private theorem alt_verify {body : Script} (balanced : BalancedControlFlow body) (safe : AltStackIndependent body) :
    AltStackIndependent (compileVerify body) := by
  intro input alt output outAlt flags ctx run
  have unfused := LeanMiniscript.Miniscript.Eval.compileVerify_success_inverse balanced run
  have verifySafe : AltStackIndependent [.op .OP_VERIFY] := alt_atom (by simp [AltFreeAtom, NonConditional])
  obtain ⟨eq, transfer⟩ := alt_append balanced safe verifySafe _ _ _ _ _ _ unfused
  exact ⟨eq, fun replacement => Eval.compileVerify_success balanced (transfer replacement)⟩

end

/-- The compiler brackets every use of the alternate stack. The same syntax
certificate can be interpreted with the model or with a transaction oracle. -/
inductive ScopedAltStack : Script → Prop where
  | nil : ScopedAltStack []
  | atom {e} : NonConditional e ∧ e ≠ .op .OP_TOALTSTACK ∧ e ≠ .op .OP_FROMALTSTACK → ScopedAltStack [e]
  | append {x y} : BalancedControlFlow x → ScopedAltStack x → ScopedAltStack y → ScopedAltStack (x ++ y)
  | single (neg : Bool) {x} : BalancedControlFlow x → ScopedAltStack x →
      ScopedAltStack ([.op (if neg then .OP_NOTIF else .OP_IF)] ++ x ++ [.op .OP_ENDIF])
  | branch (neg : Bool) {x y} : BalancedControlFlow x → BalancedControlFlow y → ScopedAltStack x → ScopedAltStack y →
      ScopedAltStack ([.op (if neg then .OP_NOTIF else .OP_IF)] ++ x ++ [.op .OP_ELSE] ++ y ++ [.op .OP_ENDIF])
  | save {x} : BalancedControlFlow x → ScopedAltStack x →
      ScopedAltStack ([.op .OP_TOALTSTACK] ++ x ++ [.op .OP_FROMALTSTACK])
  | verify {x} : BalancedControlFlow x → ScopedAltStack x → ScopedAltStack (compileVerify x)

theorem ScopedAltStack.independent [PrimitiveModel] {code} (scope : ScopedAltStack code) : AltStackIndependent code := by
  induction scope with
  | nil => exact alt_nil
  | atom h => exact alt_atom h
  | append bal _ _ hx hy => exact alt_append bal hx hy
  | single v bal _ hx => exact alt_single v bal hx
  | branch v bx by' _ _ hx hy => exact alt_branch v bx by' hx hy
  | save bal _ hx => exact alt_scope bal hx
  | verify bal _ hx => exact alt_verify bal hx

private theorem alt_atoms {script : Script}
    (safe : ∀ element ∈ script, AltFreeAtom element) : ScopedAltStack script := by
  induction script with
  | nil => exact ScopedAltStack.nil
  | cons element tail ih =>
    exact ScopedAltStack.append (.atom (safe element (by simp)).1)
      (ScopedAltStack.atom (safe element (by simp))) (ih (fun x h => safe x (by simp [h])))

private theorem alt_keyPushes (keys : List PubKey) : ScopedAltStack (compileKeyPushes keys) := by
  induction keys with
  | nil => exact ScopedAltStack.nil
  | cons key keys ih =>
    exact ScopedAltStack.append (.atom (by trivial)) (ScopedAltStack.atom (by simp [NonConditional])) ih

private theorem keyPushes_balanced (keys : List PubKey) : BalancedControlFlow (compileKeyPushes keys) := by
  induction keys with
  | nil => exact .nil
  | cons key keys ih => exact .append (.atom (by trivial)) ih

private theorem alt_checkSigAddTail (keys : List PubKey) :
    ScopedAltStack (compileCheckSigAddTail keys) := by
  induction keys with
  | nil => exact ScopedAltStack.nil
  | cons key keys ih =>
    apply ScopedAltStack.append
      (BalancedControlFlow.ofAllNonConditional (by simp [AllNonConditional, NonConditional]))
      (alt_atoms (by simp [AltFreeAtom, NonConditional])) ih

private theorem alt_checkSigAdd (keys : List PubKey) : ScopedAltStack (compileCheckSigAdd keys) := by
  cases keys with
  | nil => exact ScopedAltStack.atom (by simp [NonConditional])
  | cons key keys =>
    exact ScopedAltStack.append
      (BalancedControlFlow.ofAllNonConditional (by simp [AllNonConditional, NonConditional]))
      (alt_atoms (by simp [AltFreeAtom, NonConditional])) (alt_checkSigAddTail keys)

mutual

/-- Every conforming compiler derivation scopes its alternate-stack accesses.
Each alternate-stack scope saves and restores one operand. -/
theorem Bip379Compilation.scopedAltStack
    {keyHash : PubKey → Hash160} {fragment : CoreFragment} {script : Script}
    (conforms : Bip379Compilation keyHash fragment script) : ScopedAltStack script := by
  cases conforms with
  | zero | one | pkK | pkH | older | after | sha256 | hash256 | ripemd160 | hash160 =>
      exact alt_atoms (by simp [AltFreeAtom, NonConditional])
  | andV x y => exact ScopedAltStack.append x.balancedControlFlow x.scopedAltStack y.scopedAltStack
  | andB x y =>
      exact ScopedAltStack.append (.append x.balancedControlFlow y.balancedControlFlow)
        (ScopedAltStack.append x.balancedControlFlow x.scopedAltStack y.scopedAltStack)
        (ScopedAltStack.atom (by simp [NonConditional]))
  | orB x y =>
      exact ScopedAltStack.append (.append x.balancedControlFlow y.balancedControlFlow)
        (ScopedAltStack.append x.balancedControlFlow x.scopedAltStack y.scopedAltStack)
        (ScopedAltStack.atom (by simp [NonConditional]))
  | orC x y =>
      simpa [branchOpcode, List.append_assoc] using ScopedAltStack.append x.balancedControlFlow
        x.scopedAltStack (ScopedAltStack.single true y.balancedControlFlow y.scopedAltStack)
  | orD x y =>
      have prefixSafe : ScopedAltStack [.op .OP_IFDUP] :=
        ScopedAltStack.atom (by simp [NonConditional])
      simpa [branchOpcode, List.append_assoc] using ScopedAltStack.append x.balancedControlFlow
        x.scopedAltStack (ScopedAltStack.append (.atom (by trivial)) prefixSafe
          (ScopedAltStack.single true y.balancedControlFlow y.scopedAltStack))
  | orI x y =>
      exact ScopedAltStack.branch false x.balancedControlFlow y.balancedControlFlow
        x.scopedAltStack y.scopedAltStack
  | andor x y z =>
      simpa [branchOpcode, List.append_assoc] using ScopedAltStack.append x.balancedControlFlow
        x.scopedAltStack (ScopedAltStack.branch true z.balancedControlFlow y.balancedControlFlow
          z.scopedAltStack y.scopedAltStack)
  | a child => exact ScopedAltStack.save child.balancedControlFlow child.scopedAltStack
  | s child =>
      exact ScopedAltStack.append (.atom (by trivial))
        (ScopedAltStack.atom (by simp [NonConditional])) child.scopedAltStack
  | c child =>
      exact ScopedAltStack.append child.balancedControlFlow child.scopedAltStack
        (ScopedAltStack.atom (by simp [NonConditional]))
  | v child verified =>
      rw [verified.eq_compileVerify]
      exact ScopedAltStack.verify child.balancedControlFlow child.scopedAltStack
  | d child =>
      have prefixSafe : ScopedAltStack [.op .OP_DUP] :=
        ScopedAltStack.atom (by simp [NonConditional])
      simpa [branchOpcode, List.append_assoc] using ScopedAltStack.append (.atom (by trivial)) prefixSafe
        (ScopedAltStack.single false child.balancedControlFlow child.scopedAltStack)
  | j child =>
      have prefixSafe : ScopedAltStack [.op .OP_SIZE, .op .OP_0NOTEQUAL] :=
        alt_atoms (by simp [AltFreeAtom, NonConditional])
      simpa [branchOpcode, List.append_assoc] using ScopedAltStack.append
        (BalancedControlFlow.ofAllNonConditional (by simp [AllNonConditional, NonConditional])) prefixSafe
        (ScopedAltStack.single false child.balancedControlFlow child.scopedAltStack)
  | n child =>
      exact ScopedAltStack.append child.balancedControlFlow child.scopedAltStack
        (ScopedAltStack.atom (by simp [NonConditional]))
  | thresh children =>
      exact ScopedAltStack.append children.balancedControlFlow children.scopedAltStack
        (alt_atoms (by simp [AltFreeAtom, NonConditional]))
  | @multi k keys keyScript keysConform =>
      rw [keysConform.eq_compileKeyPushes]
      have keyBalanced := keyPushes_balanced keys
      exact ScopedAltStack.append (.append (.atom (by trivial)) keyBalanced)
        (ScopedAltStack.append (.atom (by trivial))
          (ScopedAltStack.atom (by simp [NonConditional])) (alt_keyPushes _))
        (alt_atoms (by simp [AltFreeAtom, NonConditional]))
  | multiA k keys =>
      rw [keys.eq_compileCheckSigAdd]
      exact ScopedAltStack.append (compileCheckSigAdd_balancedControlFlow _) (alt_checkSigAdd _)
        (alt_atoms (by simp [AltFreeAtom, NonConditional]))

/-- Threshold compilation sequences one first child with its arithmetic tail. -/
theorem Bip379ThreshCompilation.scopedAltStack
    {keyHash : PubKey → Hash160} {fragments : List CoreFragment} {script : Script}
    (conforms : Bip379ThreshCompilation keyHash fragments script) : ScopedAltStack script := by
  cases conforms with
  | nil => exact ScopedAltStack.nil
  | cons first tail =>
      exact ScopedAltStack.append first.balancedControlFlow first.scopedAltStack tail.scopedAltStack

/-- Each threshold-tail ADD operates only on the main stack. -/
theorem Bip379ThreshTailCompilation.scopedAltStack
    {keyHash : PubKey → Hash160} {fragments : List CoreFragment} {script : Script}
    (conforms : Bip379ThreshTailCompilation keyHash fragments script) : ScopedAltStack script := by
  cases conforms with
  | nil => exact ScopedAltStack.nil
  | cons first tail =>
      exact ScopedAltStack.append (.append first.balancedControlFlow (.atom (by trivial)))
        (ScopedAltStack.append first.balancedControlFlow first.scopedAltStack
          (ScopedAltStack.atom (by simp [NonConditional])))
        tail.scopedAltStack

end

theorem Bip379Compilation.altStackIndependent [PrimitiveModel]
    {keyHash : PubKey → Hash160} {fragment : CoreFragment} {script : Script}
    (conforms : Bip379Compilation keyHash fragment script) : AltStackIndependent script :=
  conforms.scopedAltStack.independent

theorem Bip379ThreshCompilation.altStackIndependent
    {keyHash : PubKey → Hash160} {fragments : List CoreFragment} {script : Script}
    (conforms : Bip379ThreshCompilation keyHash fragments script) : AltStackIndependent script :=
  conforms.scopedAltStack.independent

theorem Bip379ThreshTailCompilation.altStackIndependent
    {keyHash : PubKey → Hash160} {fragments : List CoreFragment} {script : Script}
    (conforms : Bip379ThreshTailCompilation keyHash fragments script) : AltStackIndependent script :=
  conforms.scopedAltStack.independent

/-- Alternate-stack independence holds for every raw fragment and key-hash
resolver, including nested thresholds and optimized VERIFY wrappers. -/
theorem compileWithKeyHash_altStackIndependent [PrimitiveModel] (keyHash : PubKey → Hash160) (fragment : CoreFragment) :
    AltStackIndependent (compileWithKeyHash keyHash fragment) :=
  (compileWithKeyHash_conforms keyHash fragment).altStackIndependent

/-- The model compiler preserves and permits replacing any incoming alternate stack. -/
theorem compile_altStackIndependent [PrimitiveModel] (fragment : CoreFragment) : AltStackIndependent (compile fragment) :=
  compileWithKeyHash_altStackIndependent modelKeyHash fragment

/-- Transfer a successful compiled run to any alternate stack, preserving the
exact main-stack result, flags and transaction context. -/
theorem Eval.compile_replace_altStack [PrimitiveModel] {fragment : CoreFragment}
    {input alt output outAlt : Stack} {flags : ScriptFlags} {ctx : TxContext}
    (run : Eval (compile fragment) input alt flags ctx (.success output outAlt)) (replacement : Stack) :
    outAlt = alt ∧ Eval (compile fragment) input replacement flags ctx (.success output replacement) := by
  obtain ⟨preserved, transfer⟩ := compile_altStackIndependent fragment _ _ _ _ _ _ run
  exact ⟨preserved, transfer replacement⟩

/-- Remove an arbitrary preserved alternate-stack suffix from a successful run. -/
theorem Eval.compile_remove_altStack_suffix {fragment : CoreFragment}
    {input output own suffix : Stack} {flags : ScriptFlags} {ctx : TxContext}
    (run : Eval (compile fragment) input (own ++ suffix) flags ctx (.success output (own ++ suffix))) :
    Eval (compile fragment) input own flags ctx (.success output own) :=
  (Eval.compile_replace_altStack run own).2

/-- A compiled child can run with an empty alternate stack even when the
original run was surrounded by a wrapper's saved items. -/
theorem Eval.compile_erase_altStack [PrimitiveModel] {fragment : CoreFragment}
    {input alt output outAlt : Stack} {flags : ScriptFlags} {ctx : TxContext}
    (run : Eval (compile fragment) input alt flags ctx (.success output outAlt)) :
    Eval (compile fragment) input [] flags ctx (.success output []) :=
  (Eval.compile_replace_altStack run []).2

end LeanMiniscript.Miniscript
