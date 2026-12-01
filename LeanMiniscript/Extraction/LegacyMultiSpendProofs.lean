import LeanMiniscript.Extraction.LegacySpendObligations
import LeanMiniscript.Extraction.LegacyExecutionFrameProofs
import LeanMiniscript.Miniscript.SatisfactionGeneratedProofs.Multisig
import LeanMiniscript.Extraction.BoundaryByteProofs

namespace LeanMiniscript.Miniscript.Legacy

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

private abbrev baseCtx (ctx : TxContext) := {ctx with sigVersion := SignatureVersion.base, taproot := none}

private inductive Pushes : Script → Stack → Prop where
  | nil : Pushes [] []
  | data {x : ByteArray} {rest vals} (width : x.size < 76) (tail : Pushes rest vals) :
      Pushes (.pushData x :: rest) (x :: vals)
  | number {n : Int} {rest vals} (width : (scriptNum n).size < 76) (tail : Pushes rest vals) :
      Pushes (.pushNum n :: rest) (scriptNum n :: vals)

private theorem Pushes.short {pre vals} (h : Pushes pre vals) : ∀ el ∈ pre, el.pushSize < 76 := by
  induction h with
  | nil => simp
  | data w _ ih | number w _ ih => exact fun el mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ w) (ih el)

private theorem Pushes.exec {pre vals} (h : Pushes pre vals) (o : ByteArray → CryptoOracle)
    (b : ByteArray) (pos : Nat) (s : Stack) (f : ScriptFlags) (ctx : TxContext) (tail : Script)
    (depth : s.length ≤ 1000) :
    evaluateScriptCodeRuntime o b pos 0 (pre ++ tail) {stack := s, altStack := [], weight := 0} f (baseCtx ctx) =
      if 1000 < s.length + vals.length then .error (.script .stackSize) else
        evaluateScriptCodeRuntime o b (pos + vals.length) 0 tail
          {stack := vals.reverse ++ s, altStack := [], weight := 0} f (baseCtx ctx) := by
  induction h generalizing pos s with
  | nil => simp [Nat.not_lt.mpr depth]
  | data w _ ih | number w _ ih =>
    have small : ¬520 < _ := Nat.not_lt.mpr (w.le.trans (by decide : 76 ≤ 520))
    by_cases overflow : 1000 < s.length + 1
    · have full : ∀ n, 1000 < s.length + (n+1) := by omega
      simp +decide [evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep,
        removeSignatures, chargeOperations, runtimeInstruction, executeRuntimeElement, prepareValidationWeight,
        ScriptElement.underTimelockFlags, ScriptElement.pushSize, maxScriptElementSize, maxStackSize, evaluate,
        checkRuntimeStack, small, overflow, full, bind, Except.bind, pure, Except.pure]
    · have room : s.length + 1 ≤ 1000 := by omega
      simp +decide [evaluateScriptCodeRuntime, runtimeStep, ScriptCodeOracles.forStep,
        removeSignatures, chargeOperations, runtimeInstruction, executeRuntimeElement, prepareValidationWeight,
        ScriptElement.underTimelockFlags, ScriptElement.pushSize, maxScriptElementSize, maxStackSize, evaluate,
        checkRuntimeStack, small, overflow, bind, Except.bind, pure, Except.pure]
      rw [ih (pos + 1) _ (by simpa using room)]
      simp [Nat.add_left_comm, Nat.add_comm]

private theorem secWidth {k : PubKey} (ok : KeyEncoding.validatePublicKey k.bytes = true) :
    k.bytes.size = 33 ∨ k.bytes.size = 65 := by
  unfold KeyEncoding.validatePublicKey at ok
  split at ok
  · rename_i t; exact Or.inl (beq_iff_eq.mp (Bool.and_eq_true_iff.mp t).1)
  · split at ok
    · rename_i t; exact Or.inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp t).1)
    · contradiction

theorem multi_params {t k keys} (c : Compiled t (.multi k keys)) :
    1 ≤ k ∧ k ≤ keys.length ∧ keys.length ≤ 20 ∧ ∀ key ∈ keys, KeyEncoding.validatePublicKey key.bytes = true := by
  have ok := c.allowed
  simpa [fragmentAllowed, and_assoc] using ok

private theorem countSize {n : Nat} (h : n ≤ 20) : (scriptNat n).size < 76 := by
  have decoded := decodeScriptNum_scriptNat_multi_count n {} h
  unfold decodeScriptNum at decoded
  split at decoded
  · contradiction
  · change ¬ (scriptNat n).size > 4 at ‹¬ _›
    omega

private theorem keysPush {keys : List PubKey} {tail vals} (push : Pushes tail vals)
    (valid : ∀ k ∈ keys, KeyEncoding.validatePublicKey k.bytes = true) :
    Pushes (compileKeyPushes keys ++ tail) (keys.map PubKey.bytes ++ vals) := by
  induction keys with
  | nil => exact push
  | cons k keys ih =>
    obtain w | w := secWidth (valid k (by simp)) <;>
      exact .data (by omega) (ih fun j hj => valid j (by simp [hj]))

private def multiPrefix (k : Nat) (keys : List PubKey) : Script :=
  .pushNum k :: compileKeyPushes keys ++ [.pushNum keys.length]

private def literals (k : Nat) (keys : List PubKey) : Stack :=
  scriptNat k :: keys.map PubKey.bytes ++ [scriptNat keys.length]

private theorem prefixPush {t k keys} (c : Compiled t (.multi k keys)) : Pushes (multiPrefix k keys) (literals k keys) :=
  .number (countSize ((multi_params c).2.1.trans (multi_params c).2.2.1))
    (keysPush (.number (countSize (multi_params c).2.2.1) .nil) (multi_params c).2.2.2)

/-- All the count and SEC literals are charged against the combined stack
limit before CHECKMULTISIG executes against the original serialized bytes. -/
theorem multi_prefix {t k keys} (c : Compiled t (.multi k keys)) (f : CoreVerificationFlags)
    (ctx : TxContext) (o : SignatureVersion → ByteArray → CryptoOracle) (s : Stack) (depth : s.length ≤ 1000) :
    executeCoreScript f ctx o {scriptBytes := c.bytes, stack := s} =
      if 1000 < s.length + (keys.length + 2) then .error (.script .stackSize) else
        evaluateScriptCodeRuntime (o .base) c.bytes (keys.length + 2) 0 [.op .OP_CHECKMULTISIG]
          {stack := scriptNat keys.length :: (keys.map PubKey.bytes).reverse ++ scriptNat k :: s,
           altStack := [], weight := 0} f.script (baseCtx ctx) := by
  have layout : compileConcrete (.multi k keys) = multiPrefix k keys ++ [.op .OP_CHECKMULTISIG] := by
    simp [compileConcrete, compileWithKeyHash, multiPrefix, List.append_assoc]
  have short := (prefixPush c).short
  have size : c.bytes.size ≤ 10000 := by cases t with
    | bare => exact c.sizeBound
    | p2sh => exact c.sizeBound.trans (by decide : 520 ≤ 10000)
  have small : ∀ x ∈ compileConcrete (.multi k keys), x.pushSize < 76 := by
    rw [layout]
    intro el mem
    rcases List.mem_append.mp mem with h | h
    · exact short el h
    · rw [List.mem_singleton.mp h]; decide
  rw [execute_base_serialized _ _ _ _ _ size small c.serialized,
    layout, (prefixPush c).exec _ _ _ _ _ _ _ depth]
  simp [literals, List.reverse_append, List.append_assoc, Nat.add_assoc]

private def keyBytes : List PubKey → ByteArray
  | [] => ByteArray.empty
  | k :: ks => (Psbt.pushData k.bytes ++ keyBytes ks)

private theorem keysLayout {ks : List PubKey} (valid : ∀ k ∈ ks, KeyEncoding.validatePublicKey k.bytes = true)
    {tail : Script} {out : ByteArray} (ser : serializeScript tail = .ok out) :
    serializeScript (compileKeyPushes ks ++ tail) = .ok (keyBytes ks ++ out) := by
  induction ks with
  | nil => simp [keyBytes, compileKeyPushes, ser]
  | cons k ks ih =>
    have ind := ih fun j h => valid j (by simp [h])
    have w := secWidth (valid k (by simp))
    have push : serializePushData k.bytes = .ok (Psbt.pushData k.bytes) := by
      have width : k.bytes.size < 65536 := by omega
      rcases w with w | w <;> simp [serializePushData, w, Psbt.LegacyScriptSig.push_eq _ width]
    simp [compileKeyPushes, serializeScript, serializeElement, push, ind, keyBytes, ByteArray.append_assoc,
      bind, Except.bind, pure, Except.pure]

private theorem keyBytesBound (ks : List PubKey) (valid : ∀ k ∈ ks, KeyEncoding.validatePublicKey k.bytes = true) :
    34 * ks.length ≤ (keyBytes ks).size := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have w := secWidth (valid k (by simp))
    have bound := ih fun j h => valid j (by simp [h])
    have sz : (Psbt.pushData k.bytes).size = 1 + k.bytes.size := by
      rcases w with w | w <;> simp [Psbt.pushData, ScriptBytes.pushData, w]
    simp [keyBytes, sz, Nat.mul_add]
    omega

private theorem countBytes (n : Nat) (h : n ≤ 20) :
    ∃ b, serializePushNum n = .ok b ∧ 1 ≤ b.size := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨
      n = 19 ∨ n = 20 := by omega
  rcases options with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;>
    exact ⟨_, rfl, by decide⟩

private theorem multiLayout {t k keys} (c : Compiled t (.multi k keys)) {a b}
    (ha : serializePushNum k = .ok a) (hb : serializePushNum keys.length = .ok b) :
    c.bytes = a ++ (keyBytes keys ++ (b ++ ByteArray.mk #[0xae])) := by
  apply Except.ok.inj (c.serialized.symm.trans ?_)
  have ending : serializeScript [.pushNum (keys.length : Int), .op .OP_CHECKMULTISIG] =
      .ok (b ++ ByteArray.mk #[0xae]) := by
    simp [serializeScript, serializeElement, hb, bind, Except.bind, pure, Except.pure]; rfl
  have inner := keysLayout (multi_params c).2.2.2 ending
  simp [compileConcrete, compileWithKeyHash, serializeScript, serializeElement, ha, inner,
    bind, Except.bind, pure, Except.pure]

theorem multi_output_shape {t k keys} (c : Compiled t (.multi k keys)) :
    decodeCoreWitnessProgram? c.bytes = none ∧ coreScriptIsP2SH c.bytes = false := by
  obtain ⟨pos, bound, limit, valid⟩ := multi_params c
  obtain ⟨a, ha, lenA⟩ := countBytes k (bound.trans limit)
  obtain ⟨b, hb, lenB⟩ := countBytes keys.length limit
  have layout := multiLayout c ha hb
  have size : c.bytes.size = a.size + ((keyBytes keys).size + (b.size + 1)) := by simp [layout]
  have keyBound := keyBytesBound keys valid
  have notSH : coreScriptIsP2SH c.bytes = false := by simp [coreScriptIsP2SH, show c.bytes.size ≠ 23 by omega]
  refine ⟨?_, notSH⟩
  by_cases large : 42 < c.bytes.size
  · simp [decodeCoreWitnessProgram?, large]
  have one : keys.length = 1 := by omega
  have threshold : k = 1 := by omega
  subst k
  cases keys with
  | nil => contradiction
  | cons key ks =>
    have nil : ks = [] := by simpa using one
    subst ks
    have code := multiLayout c (a := ⟨#[0x51]⟩) (b := ⟨#[0x51]⟩) rfl rfl
    have width := secWidth (valid key (by simp))
    have small : key.bytes.size < 76 := by omega
    let pre := ByteArray.mk #[0x51]
    let op := ByteArray.mk #[UInt8.ofNat key.bytes.size]
    let endBytes := ByteArray.mk #[0x51] ++ ByteArray.mk #[0xae]
    have layout' : c.bytes = (pre ++ op) ++ key.bytes ++ endBytes := by
      simpa [keyBytes, Psbt.pushData, ScriptBytes.pushData, small, pre, op, endBytes, ByteArray.append_assoc] using code
    have len : c.bytes.size = 4 + key.bytes.size := by
      rw [layout']; simp only [ByteArray.size_append, show pre.size = 1 from rfl, show op.size = 1 from rfl, show endBytes.size = 2 from rfl]; omega
    have snd : c.bytes[1]! = UInt8.ofNat key.bytes.size := by
      rw [layout']
      have lt : 1 < (pre ++ op).size := by rw [ByteArray.size_append]; change 1 < 1 + 1; decide
      rw [getElem!_pos _ _ (by simp only [ByteArray.size_append] at *; omega),
        ByteArray.getElem_append_left (by simp only [ByteArray.size_append] at *; omega), ByteArray.getElem_append_left lt]
      rfl
    rw [VerifyBoundary.program_eq]
    simp [VerifyBoundary.program?, snd, Nat.mod_eq_of_lt (by omega : key.bytes.size < 256),
      show c.bytes.size ≠ key.bytes.size + 2 by omega]

/-- Operands reached after the compiled k-of-n header has pushed its keys and counts. -/
def multiOperands (k : Nat) (keys : List PubKey) (s : Stack) : CheckMultiSigOperands :=
  {pubkeys := (keys.map PubKey.bytes).reverse, signatures := s.take k,
   dummy := (s.drop k).head?, rest := (s.drop k).tail}

theorem decode_multi_operands {k : Nat} {keys : List PubKey}
    (threshold : k ≤ keys.length) (keyBound : keys.length ≤ 20) (s : Stack) (f : ScriptFlags) :
    decodeCheckMultiSigOperands f
      (scriptNat keys.length :: (keys.map PubKey.bytes).reverse ++ scriptNat k :: s) =
    if s.length < k then .error .stackUnderflow else .ok (multiOperands k keys s) := by
  have nd := decodeScriptNum_scriptNat_multi_count keys.length f keyBound
  have kd := decodeScriptNum_scriptNat_multi_count k f (threshold.trans keyBound)
  have keyInt : ¬(20 : Int) < keys.length := by omega
  have count : ¬keys.length < k := by omega
  simp only [Int.ofNat_eq_natCast] at nd
  have nonneg : ¬((keys.length : Int) < 0) := by omega
  simp only [Int.ofNat_eq_natCast] at kd
  have kNonneg : ¬((k : Int) < 0) := by omega
  simp [-List.head?_drop, -List.tail_drop, nonneg, kNonneg, decodeCheckMultiSigOperands, bind, Except.bind, nd, kd, keyInt,
    maxPubKeysPerMultiSig, count, multiOperands]
  by_cases under : s.length < k <;> simp [under, -List.head?_drop, -List.tail_drop]
  cases s.drop k <;> rfl

/-- BASE deletion and the first matching, NULLFAIL or dummy error for a
decoded CHECKMULTISIG frame. -/
def multiResult (o : ByteArray → CryptoOracle) (f : ScriptFlags) (ctx : TxContext)
    (bytes : ByteArray) (ops : CheckMultiSigOperands) : Except ScriptError Stack := do
  let (code, removed) := removeSignatures bytes ops.signatures
  if removed > 0 && f.constScriptCode then throw .sigFindAndDelete
  let value ← checkMultiSigFor (o code).checkSig f (baseCtx ctx) ops.signatures ops.pubkeys
  if value = true ∨ nullFailSatisfied f ops.signatures then
    checkMultiSigDummy f ops.dummy
    return boolToElement value :: ops.rest
  else throw .sigNullFail

private theorem lastOpcode {t k keys} (c : Compiled t (.multi k keys)) (s : Stack)
    (f : CoreVerificationFlags) (ctx : TxContext) (o : SignatureVersion → ByteArray → CryptoOracle)
    (depth : s.length + (keys.length + 2) ≤ 1000) :
    evaluateScriptCodeRuntime (o .base) c.bytes (keys.length + 2) 0 [.op .OP_CHECKMULTISIG]
        {stack := scriptNat keys.length :: (keys.map PubKey.bytes).reverse ++ scriptNat k :: s,
         altStack := [], weight := 0} f.script (baseCtx ctx) =
      if s.length < k then .error (.script .stackUnderflow) else
        (multiResult (o .base) f.script ctx c.bytes (multiOperands k keys s)).mapError CoreVerificationError.script := by
  let ops := multiOperands k keys s
  have nd := decodeScriptNum_scriptNat_multi_count keys.length f.script (multi_params c).2.2.1
  have keyBound := (multi_params c).2.2.1
  have bound : ¬ (20 : Int) < keys.length := by omega
  simp only [Int.ofNat_eq_natCast] at nd
  have nonneg : ¬((keys.length : Int) < 0) := by omega
  have cost : ¬ 201 < 1 + keys.length := by omega
  have room : ¬1000 < ops.rest.length + 1 := by
    dsimp [ops, multiOperands]
    simp
    omega
  have decoded := decode_multi_operands (multi_params c).2.1 (multi_params c).2.2.1 s f.script
  by_cases under : s.length < k
  · simp [under] at decoded
    simp +decide [evaluateScriptCodeRuntime, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
      multisigKeyCount, baseCtx, nd, nonneg, bound, cost, maxPubKeysPerMultiSig, maxOpsPerScript, ScriptCodeOracles.forStep,
      instructionSignatures, decoded, removeSignatures, runtimeInstruction, executeRuntimeElement,
      prepareValidationWeight, ScriptElement.underTimelockFlags,
      evaluate, decodeCheckMultiSigOperandsFor, under, bind, Except.bind, Except.map, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  · have dec : decodeCheckMultiSigOperands f.script
        (scriptNat keys.length :: (keys.map PubKey.bytes).reverse ++ scriptNat k :: s) = .ok ops := by
      simpa only [if_neg under] using decoded
    simp only [List.cons_append] at dec
    rw [if_neg under]
    change _ = (multiResult (o .base) f.script ctx c.bytes ops).mapError _
    cases del : removeSignatures c.bytes ops.signatures with
    | mk code n =>
      by_cases guard : (decide (0 < n) && f.script.constScriptCode) = true
      all_goals
        cases ck : checkMultiSigFor (o .base code).checkSig f.script (baseCtx ctx) ops.signatures ops.pubkeys with
        | error e =>
          simp only [baseCtx] at ck
          simp +decide [evaluateScriptCodeRuntime, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
            multisigKeyCount, nd, nonneg, bound, cost, maxPubKeysPerMultiSig, maxOpsPerScript, ScriptCodeOracles.forStep,
            instructionSignatures, dec, del, guard, multiResult, runtimeInstruction, executeRuntimeElement,
            prepareValidationWeight, ScriptElement.underTimelockFlags,
            evaluate, decodeCheckMultiSigOperandsFor, ck, bind, Except.bind, Except.map, Except.mapError, pure,
            Except.pure, throw, throwThe, MonadExceptOf.throw, baseCtx]
        | ok value =>
          simp only [baseCtx] at ck
          by_cases allowed : value = true ∨ nullFailSatisfied f.script ops.signatures <;>
            cases dummy : checkMultiSigDummy f.script ops.dummy <;>
            simp +decide [evaluateScriptCodeRuntime, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount,
              multisigKeyCount, nd, nonneg, bound, cost, maxPubKeysPerMultiSig, maxOpsPerScript, ScriptCodeOracles.forStep,
              instructionSignatures, dec, del, guard, multiResult, runtimeInstruction, executeRuntimeElement,
              prepareValidationWeight, ScriptElement.underTimelockFlags,
              evaluate, decodeCheckMultiSigOperandsFor, ck, allowed, dummy, room, checkRuntimeStack, maxStackSize,
              bind, Except.bind, Except.map, Except.mapError, pure, Except.pure, throw, throwThe,
              MonadExceptOf.throw, baseCtx]

/-- The complete raw BASE verdict of a checked multisig script. -/
theorem execute_multi {t k keys} (c : Compiled t (.multi k keys)) (f : CoreVerificationFlags)
    (ctx : TxContext) (o : SignatureVersion → ByteArray → CryptoOracle) (s : Stack) (depth : s.length ≤ 1000) :
    executeCoreScript f ctx o {scriptBytes := c.bytes, stack := s} =
      if 1000 < s.length + (keys.length + 2) then .error (.script .stackSize)
      else if s.length < k then .error (.script .stackUnderflow)
      else (multiResult (o .base) f.script ctx c.bytes
        {pubkeys := (keys.map PubKey.bytes).reverse, signatures := s.take k,
         dummy := (s.drop k).head?, rest := (s.drop k).tail}).mapError CoreVerificationError.script := by
  rw [multi_prefix c f ctx o s depth]
  split
  · rfl
  · exact lastOpcode c s f ctx o (by omega)

private theorem Pushes.segment {code vals} (pushes : Pushes code vals) {t root} (s : Spend t root)
    (st : RuntimeState) (active : st.conditions.all id = true)
    (room : st.stack.length + st.altStack.length + vals.length ≤ 1000) :
    runSegment ⟨s.oracles .base, s.compiled.bytes⟩ s.flags.script s.context code st =
      .ok {st with stack := vals.reverse ++ st.stack} := by
  induction pushes generalizing st with
  | nil => simp [runSegment]
  | data width _ ih | number width _ ih =>
    have stepRoom : ¬1000 < st.stack.length + 1 + st.altStack.length := by simp at room; omega
    have small := Nat.not_lt.mpr (width.le.trans (by decide : 76 ≤ 520))
    simp only [List.length_cons] at room
    simp [runSegment, runtimeStep, chargeOperations, ScriptCodeOracles.forStep, removeSignatures,
      runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize, ScriptElement.underTimelockFlags,
      prepareValidationWeight, evaluate, checkRuntimeStack, active, stepRoom, small, maxStackSize,
      maxScriptElementSize, bind, Except.bind, pure, Except.pure]
    apply ih <;> first | exact active | (simp; omega)

/-- An active multisig child consumes its signatures and historical dummy
above both protected stacks. The BASE charge includes every public key,
also when the compiler fuses the trailing VERIFY. -/
theorem BaseFrame.multi {t root} (s : Spend t root) {k : Nat} {keys : List PubKey}
    (allowed : fragmentAllowed (.multi k keys) = true) (sigs : Stack) (count : sigs.length = k)
    (value verify : Bool) (verified : verify = true → value = true)
    (fixed : s.flags.script.constScriptCode = true → (removeSignatures s.compiled.bytes sigs).2 = 0)
    (matchKeys : checkMultiSigFor (s.oracles .base (removeSignatures s.compiled.bytes sigs).1).checkSig s.flags.script s.context
      sigs (keys.map PubKey.bytes).reverse = .ok value)
    (nullFail : value = true ∨ nullFailSatisfied s.flags.script sigs) :
    BaseFrame s (compileConcrete (if verify then .v (.multi k keys) else .multi k keys))
      (sigs ++ [falseElement]) (if verify then [] else [boolToElement value])
      (1 + keys.length) (k + keys.length + 3) := by
  obtain ⟨_, threshold, bound, valid⟩ : 1 ≤ k ∧ k ≤ keys.length ∧ keys.length ≤ 20 ∧
      ∀ j ∈ keys, KeyEncoding.validatePublicKey j.bytes = true := by simpa [fragmentAllowed, and_assoc] using allowed
  have packed : Pushes (multiPrefix k keys) (literals k keys) :=
    .number (countSize (threshold.trans bound)) (keysPush (.number (countSize bound) .nil) valid)
  have code : compileConcrete (.multi k keys) = multiPrefix k keys ++ [.op .OP_CHECKMULTISIG] := by
    simp [compileConcrete, compileWithKeyHash, multiPrefix, List.append_assoc]
  have layout : compileConcrete (if verify then .v (.multi k keys) else .multi k keys) =
      multiPrefix k keys ++ [.op (if verify then .OP_CHECKMULTISIGVERIFY else .OP_CHECKMULTISIG)] := by
    cases verify with
    | false => exact code
    | true =>
      change compileVerify (compileConcrete (.multi k keys)) = _
      rw [code, compileVerify_append_singleton]
      rfl
  intro st active room fits
  let args := sigs ++ falseElement :: st.stack
  let input := scriptNat keys.length :: (keys.map PubKey.bytes).reverse ++ scriptNat k :: args
  let operands : CheckMultiSigOperands := ⟨(keys.map PubKey.bytes).reverse, sigs, some falseElement, st.stack⟩
  have pushes := packed.segment s {st with stack := args} active (by simp [args, literals, count]; omega)
  have pushed : (literals k keys).reverse ++ args = input := by simp [literals, input, List.reverse_append, List.append_assoc]
  have dec : decodeCheckMultiSigOperands s.flags.script input = .ok operands := by
    rw [show input = _ from rfl, decode_multi_operands threshold bound args s.flags.script]
    simp [args, multiOperands, operands, ← count, -List.head?_drop, -List.tail_drop]
  have dummy : checkMultiSigDummy s.flags.script (some falseElement) = .ok () := by
    simp [checkMultiSigDummy, nullDummySatisfied, stackElementEq, falseElement]
  have nd := decodeScriptNum_scriptNat_multi_count keys.length s.flags.script bound
  have small : ¬(20 : Int) < keys.length := by omega
  have budget := Nat.not_lt.mpr fits
  have stackRoom : ¬1000 < st.stack.length + (1 + st.altStack.length) := by omega
  rw [layout, runSegment_append]
  rw [List.append_assoc]
  change (runSegment _ _ _ _ {st with stack := args}).bind _ = _
  rw [pushes, pushed]
  obtain ⟨code, countDeleted, deleted⟩ :
      ∃ code n, removeSignatures s.compiled.bytes sigs = (code, n) := ⟨_, _, rfl⟩
  rw [deleted] at matchKeys fixed
  have guard : ¬(0 < countDeleted ∧ s.flags.script.constScriptCode = true) :=
    fun ⟨pos, on⟩ => (Nat.ne_of_gt pos) (fixed on)
  have dec' := dec
  dsimp only [input] at dec'
  cases verify <;> simp_all only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
  all_goals
    simp +decide [runSegment, runtimeStep, chargeOperations, chargedOperationCount, opcodeKeyCount, multisigKeyCount,
      ScriptCodeOracles.forStep, instructionSignatures, runtimeInstruction, executeRuntimeElement,
      prepareValidationWeight, ScriptElement.underTimelockFlags, evaluate, checkRuntimeStack, input,
      decodeCheckMultiSigOperandsFor, show s.context.sigVersion = .base from rfl, active, nd, small,
      maxOpsPerScript, maxPubKeysPerMultiSig, maxStackSize,
      show ¬(keys.length : Int) < 0 by omega,
      show ¬201 < st.operationCount + 1 by omega, budget, dec', operands, deleted, guard, matchKeys, nullFail, dummy,
      stackRoom, show ¬1000 < st.stack.length + st.altStack.length by omega, Nat.add_assoc,
      Except.map, bind, Except.bind, pure, Except.pure]

end LeanMiniscript.Miniscript.Legacy
