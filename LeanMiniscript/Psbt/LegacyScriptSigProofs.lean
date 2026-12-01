import LeanMiniscript.Psbt.Finalizer
import LeanMiniscript.Script.Codec.Proofs
import LeanMiniscript.Extraction.IndependentBoundaryProofs

namespace LeanMiniscript.Psbt.LegacyScriptSig

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction LeanMiniscript.Miniscript

/-- The PSBT finalizer emits a vector-length push. Its PUSHDATA2 length
field encodes the entire size when the length fits in 16 bits. -/
theorem push_eq (data : ByteArray) (width : data.size < 65536) :
    serializeLengthPrefixedPush data = .ok (Psbt.pushData data) := by
  unfold serializeLengthPrefixedPush pushDataPrefix Psbt.pushData ScriptBytes.pushData
  by_cases short : data.size < 76
  · simp [short, bind, Except.bind, pure, Except.pure]
    congr 1
  · by_cases byte : data.size < 256
    · simp [short, byte, show data.size ≤ 255 by omega, bind, Except.bind, pure, Except.pure]
      congr 1
    · simp [short, byte, show ¬data.size ≤ 255 by omega, show data.size ≤ 65535 by omega,
        bind, Except.bind, pure, Except.pure]
      congr 1

private theorem fold_prefix (acc : ByteArray) (args : Witness) :
    args.foldl (fun s b => s ++ Psbt.pushData b) acc = acc ++ serializeArguments args := by
  unfold serializeArguments
  induction args generalizing acc with
  | nil => simp
  | cons a args ih =>
    simp only [List.foldl_cons, ByteArray.empty_append]
    rw [ih (acc ++ Psbt.pushData a), ih (Psbt.pushData a), ByteArray.append_assoc]

theorem append_arguments (args more : Witness) :
    serializeArguments (args ++ more) = serializeArguments args ++ serializeArguments more := by
  simp only [serializeArguments, List.foldl_append]
  exact fold_prefix ..

/-- The wire codec assigns OP_0 to the empty vector. A nonempty vector in
this length-prefixed encoding decodes as a data push, including single-byte
numbers. MINIMALDATA is a separate interpreter check. -/
def argument (data : ByteArray) : ScriptElement :=
  if data.size = 0 then .pushNum 0 else .pushData data

private theorem decode_at (args : Witness) (width : ∀ b ∈ args, b.size < 65536)
    (tail : List UInt8) (offset : Nat) :
    deserializeScriptList ((serializeArguments args).data.toList ++ tail) offset =
      (deserializeScriptList tail (offset + (serializeArguments args).size)).map
        (fun rest => args.map argument ++ rest) := by
  induction args generalizing offset with
  | nil => simp [serializeArguments, Except.map]; split <;> assumption
  | cons b args ih =>
    have cons : serializeArguments (b :: args) = Psbt.pushData b ++ serializeArguments args := by
      simpa [serializeArguments] using append_arguments [b] args
    rw [cons]
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc]
    rw [deserializeScriptList_serializeLengthPrefixedPush _ _ (push_eq b (width b (by simp)))]
    rw [ih (fun x hx => width x (by simp [hx]))]
    simp only [ByteArray.size_append, Nat.add_assoc, List.map_cons]
    cases deserializeScriptList tail _ <;> rfl

theorem decode_bare (args : Witness) (width : ∀ b ∈ args, b.size < 65536) :
    deserializeScript (serializeArguments args) = .ok (args.map argument) := by
  simpa [deserializeScript, deserializeScriptList, Except.map] using decode_at args width [] 0

theorem decode_redeem (args : Witness) (redeem : ByteArray)
    (bounded : ∀ b ∈ args, b.size ≤ maxScriptElementSize) (fits : redeem.size ≤ maxScriptElementSize) :
    deserializeScript (serializeArguments args ++ Psbt.pushData redeem) =
      .ok (args.map argument ++ [argument redeem]) := by
  have width : ∀ b ∈ args ++ [redeem], b.size < 65536 := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with h | rfl
    · exact Nat.lt_of_le_of_lt (bounded b h) (by decide)
    · exact Nat.lt_of_le_of_lt fits (by decide)
  simpa [append_arguments, show serializeArguments [redeem] = Psbt.pushData redeem by
    simp [serializeArguments]] using decode_bare (args ++ [redeem]) width

private def header (n : Nat) : ByteArray :=
  if n < 76 then ⟨#[UInt8.ofNat n]⟩ else if n < 256 then ⟨#[0x4c, UInt8.ofNat n]⟩
  else ⟨#[0x4d, UInt8.ofNat n, UInt8.ofNat (n/256)]⟩

private theorem push_header (b : ByteArray) : Psbt.pushData b = header b.size ++ b := by
  unfold Psbt.pushData ScriptBytes.pushData header
  split <;> first | rfl | (split <;> rfl)

/-- Read a byte of a push header inside an arbitrary script. -/
private theorem header_byte (pre h b post : ByteArray) (j : Nat) (inside : j < h.size) :
    (pre ++ (h ++ b) ++ post)[pre.size + j]! = h[j]! := by
  rw [getElem!_pos (pre ++ (h ++ b) ++ post) (pre.size+j) (by simp; omega), getElem!_pos h j inside,
    ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, ByteArray.getElem_append_left inside]

private theorem read_header (pre b post : ByteArray) (op : UInt8) (w : Nat)
    (h : ByteArray) (length : h.size = 1 + w)
    (first : h[0]! = op) (push : op.toNat ≤ 0x4e)
    (width : (if op.toNat ≤ 75 then 0 else if op.toNat == 76 then 1 else if op.toNat == 77 then 2 else 4) = w)
    (payload : (if w = 0 then op.toNat else
      (List.range w).foldl (fun n j => n + h[1+j]!.toNat * 256^j) 0) = b.size) :
    readCoreRawInstruction (pre ++ (h ++ b) ++ post) pre.size =
      .ok ⟨op, b, pre.size + (h.size + b.size)⟩ := by
  let bytes := pre ++ (h ++ b) ++ post
  have fits : pre.size + 1 + w + b.size ≤ bytes.size := by simp [bytes, length]; omega
  have opcode : bytes[pre.size]! = op := by
    simpa [bytes] using (header_byte pre h b post 0 (by omega)).trans first
  have data : bytes.extract (pre.size + 1 + w) (pre.size + 1 + w + b.size) = b := by
    have middle (left : ByteArray) : (left ++ b ++ post).extract left.size (left.size + b.size) = b := by
      rw [ByteArray.extract_append]
      simp [ByteArray.extract_append_eq_right rfl rfl]
    simpa [bytes, ByteArray.append_assoc, length, Nat.add_assoc] using middle (pre ++ h)
  have field : (List.range w).foldl (fun n j => n + bytes[pre.size+1+j]!.toNat * 256^j) 0 =
      (List.range w).foldl (fun n j => n + h[1+j]!.toNat * 256^j) 0 := by
    suffices loop : ∀ (js : List Nat) (n : Nat), (∀ j ∈ js, j < w) →
        js.foldl (fun a j => a + bytes[pre.size+1+j]!.toNat * 256^j) n =
          js.foldl (fun a j => a + h[1+j]!.toNat * 256^j) n by
      exact loop _ _ (fun _ => List.mem_range.mp)
    intro js
    induction js with
    | nil => intros; rfl
    | cons j js ih =>
      intro n bound
      have small := bound j (by simp)
      simp only [List.foldl_cons, Nat.add_assoc pre.size]
      rw [show bytes[pre.size+(1+j)]! = h[1+j]! from header_byte pre h b post (1+j) (by omega)]
      simpa only [Nat.add_assoc pre.size] using ih (n + h[1+j]!.toNat * 256^j)
        (fun k hk => bound k (by simp [hk]))
  change readCoreRawInstruction bytes pre.size = _
  have amount : (if w == 0 then op.toNat else
      (List.range w).foldl (fun n j => n + bytes[pre.size+1+j]!.toNat * 256^j) 0) = b.size := by
    simpa [field] using payload
  simp only [readCoreRawInstruction, opcode, show ¬pre.size ≥ bytes.size by omega,
    show ¬op.toNat > 78 by omega, width, show ¬pre.size + 1 + w > bytes.size by omega,
    amount, show ¬pre.size + 1 + w + b.size > bytes.size by omega, data, ↓reduceIte, pure, Except.pure]
  simp [length, Nat.add_assoc]

def pushOpcode (n : Nat) : UInt8 :=
  if n < 76 then UInt8.ofNat n else if n < 256 then 0x4c else 0x4d

theorem read_argument (pre data post : ByteArray) (bound : data.size < 65536) :
    readCoreRawInstruction (pre ++ Psbt.pushData data ++ post) pre.size =
      .ok ⟨pushOpcode data.size, data, pre.size + (Psbt.pushData data).size⟩ := by
  rw [push_header, ByteArray.size_append]
  by_cases short : data.size < 76
  · have byte : (UInt8.ofNat data.size).toNat = data.size := by
      simp [Nat.mod_eq_of_lt (show data.size < 256 by omega)]
    simp only [header, pushOpcode, if_pos short]
    apply read_header pre data post (UInt8.ofNat data.size) 0 _ rfl rfl (by omega)
      (by rw [byte, if_pos (by omega)])
    exact byte
  · by_cases single : data.size < 256
    · simp only [header, pushOpcode, if_neg short, if_pos single]
      apply read_header pre data post 0x4c 1 _ rfl rfl (by decide) rfl
      change 0 + (UInt8.ofNat data.size).toNat * 1 = _
      simp [Nat.mod_eq_of_lt single]
    · simp only [header, pushOpcode, if_neg short, if_neg single]
      apply read_header pre data post 0x4d 2 _ rfl rfl (by decide) rfl
      change 0 + (UInt8.ofNat data.size).toNat * 1 + (UInt8.ofNat (data.size/256)).toNat * 256 = _
      simp [Nat.mod_eq_of_lt (show data.size / 256 < 256 by omega)]
      omega

private theorem opcode_bound (b : ByteArray) : (pushOpcode b.size).toNat ≤ 78 := by
  unfold pushOpcode
  split
  · simp [Nat.mod_eq_of_lt (show b.size < 256 by omega)]; omega
  · split <;> decide

private theorem cons_bytes (b : ByteArray) (xs : Witness) :
    serializeArguments (b :: xs) = Psbt.pushData b ++ serializeArguments xs := by
  simpa [serializeArguments] using append_arguments [b] xs

private theorem pushes_at (pre : ByteArray) (xs : Witness) (width : ∀ b ∈ xs, b.size < 65536) :
    VerifyBoundary.Pushes (pre ++ serializeArguments xs) pre.size := by
  induction xs generalizing pre with
  | nil => exact .endOfScript (by simp [serializeArguments])
  | cons b xs ih =>
    rw [cons_bytes]
    have read := read_argument pre b (serializeArguments xs) (width b (by simp))
    rw [ByteArray.append_assoc] at read
    apply VerifyBoundary.Pushes.next read (Nat.le_trans (opcode_bound b) (by decide))
    simpa only [ByteArray.append_assoc, ByteArray.size_append] using
      ih (pre ++ Psbt.pushData b) (fun x hx => width x (by simp [hx]))

theorem pushOnly (xs : Witness) (width : ∀ b ∈ xs, b.size < 65536) :
    coreScriptIsPushOnly (serializeArguments xs) = true := by
  apply (VerifyBoundary.pushOnly_iff _).mpr
  simpa using pushes_at ByteArray.empty xs width

open CoreScriptExecution

private def state (stack : Stack) (pos ordinal : Nat) : CoreRawState :=
  { runtime := { stack, altStack := [], weight := 0 }, offset := pos, opcodePosition := ordinal }

private theorem raw_step (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (req : CoreScriptExecutionRequest)
    (s : Stack) (pos ordinal stop : Nat) (b : ByteArray) :
    coreRawStep f ctx oracles req (state s pos ordinal) ⟨pushOpcode b.size, b, stop⟩ =
      if b.size > 520 then .error (.script .pushSize)
      else if f.script.minimalData && !coreLegacyMinimalPush (pushOpcode b.size).toNat b then
        .error (.script .minimalData)
      else if s.length + 1 > 1000 then .error (.script .stackSize)
      else .ok (state (b :: s) stop (ordinal+1)) := by
  have bound := opcode_bound b
  have disabled : coreLegacyDisabledOpcode (pushOpcode b.size).toNat = false := by
    simp [coreLegacyDisabledOpcode]
    omega
  by_cases big : b.size > 520
  · simp [coreRawStep, maxScriptElementSize, big, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have hi : ¬96 < (pushOpcode b.size).toNat := by omega
    have bad : (pushOpcode b.size).toNat ≠ 101 ∧ (pushOpcode b.size).toNat ≠ 102 ∧
        (pushOpcode b.size).toNat ≠ 171 := by omega
    simp [coreRawStep, state, maxScriptElementSize, big, hi, disabled, bad.1, bad.2.1, bad.2.2,
      bound, runtimeStep_pushData, runtimeInstruction, executeRuntimeElement, ScriptElement.pushSize,
      prepareValidationWeight, checkRuntimeStack, maxStackSize, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw, Except.mapError]
    split
    · rfl
    · rw [evaluate, evaluate]
      by_cases full : 1000 < s.length + 1 <;> simp [full]

/-- Stack and first error of a script containing just the finalizer's
argument pushes. The 201-op budget charges zero for every such push. -/
def pushStack (minimalData : Bool) (s : Stack) : Witness → Except CoreVerificationError Stack
  | [] => .ok s
  | b :: rest =>
    if b.size > 520 then .error (.script .pushSize)
    else if minimalData && !coreLegacyMinimalPush (pushOpcode b.size).toNat b then .error (.script .minimalData)
    else if s.length + 1 > 1000 then .error (.script .stackSize)
    else pushStack minimalData (b :: s) rest

private theorem loop_eq (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (req : CoreScriptExecutionRequest)
    (xs : Witness) (width : ∀ b ∈ xs, b.size < 65536) (pre : ByteArray) (s : Stack)
    (ordinal fuel : Nat) (source : req.scriptBytes = pre ++ serializeArguments xs)
    (enough : req.scriptBytes.size - pre.size < fuel) :
    executeCoreRawLoop f ctx oracles req fuel (state s pre.size ordinal) =
      pushStack f.script.minimalData s xs := by
  induction xs generalizing pre s ordinal fuel with
  | nil =>
    have last : req.scriptBytes.size = pre.size := by simp [source, serializeArguments]
    cases fuel with
    | zero => omega
    | succ fuel => simp [executeCoreRawLoop, state, last, pushStack]
  | cons b xs ih =>
    rw [cons_bytes] at source
    have read := read_argument pre b (serializeArguments xs) (width b (by simp))
    rw [ByteArray.append_assoc, ← source] at read
    have ⟨inside, advance, _⟩ := readCoreRawInstruction_bounds read
    simp only at advance
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [executeCoreRawLoop]
      simp only [show (state s pre.size ordinal).offset = pre.size from rfl, if_neg (Nat.not_le.mpr inside),
        read, Except.mapError,
        bind, Except.bind, raw_step, pushStack]
      by_cases big : b.size > 520
      · simp [big]
      by_cases policy : (f.script.minimalData && !coreLegacyMinimalPush (pushOpcode b.size).toNat b) = true
      · simp [big, policy]
      by_cases full : s.length + 1 > 1000
      · simp [big, policy, full]
      simp only [if_neg big, if_neg policy, if_neg full]
      have next := ih (fun x hx => width x (by simp [hx])) (pre ++ Psbt.pushData b)
        (b :: s) (ordinal+1) fuel (by simpa [ByteArray.append_assoc] using source)
        (by simp only [ByteArray.size_append]; omega)
      simpa only [ByteArray.size_append] using next

theorem execute_scriptSig (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (xs : Witness)
    (width : ∀ b ∈ xs, b.size < 65536) :
    executeCoreScript f ctx oracles { scriptBytes := serializeArguments xs } =
      if (serializeArguments xs).size > 10000 then .error (.script .scriptSize)
      else pushStack f.script.minimalData [] xs := by
  unfold executeCoreScript
  by_cases size : (serializeArguments xs).size > 10000
  · simp [size, show (SignatureVersion.base != .tapscript) = true by rfl]
  · simp only [size, ↓reduceIte, decide_false, Bool.and_false, Bool.false_eq_true]
    exact loop_eq _ _ _ _ xs width ByteArray.empty [] 0 _ (by simp) (by simp)

theorem pushStack_ok (minimal : Bool) (args : Witness) (s : Stack)
    (depth : s.length + args.length ≤ 1000)
    (allowed : ∀ b ∈ args, b.size ≤ 520 ∧
      (minimal = true → coreLegacyMinimalPush (pushOpcode b.size).toNat b = true)) :
    pushStack minimal s args = .ok (args.reverse ++ s) := by
  induction args generalizing s with
  | nil => rfl
  | cons b args ih =>
    obtain ⟨fits, encoding⟩ := allowed b (by simp)
    have policy : (minimal && !coreLegacyMinimalPush (pushOpcode b.size).toNat b) = false := by
      cases h : minimal <;> simp_all
    have room : (b :: s).length + args.length ≤ 1000 := by simp at depth ⊢; omega
    simp [pushStack, Nat.not_lt.mpr fits, policy, show ¬s.length + 1 > 1000 by simp at depth; omega,
      ih _ room (fun x hx => allowed x (by simp [hx])), List.append_assoc]

theorem pushStack_append (minimal : Bool) (xs ys : Witness) (s : Stack) :
    pushStack minimal s (xs ++ ys) = (pushStack minimal s xs).bind (fun t => pushStack minimal t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, pushStack]
    split
    · rfl
    · split
      · rfl
      · split <;> first | rfl | exact ih _

/-- Once the preceding scriptSig arguments have executed, an oversize
redeem push fails at that instruction, before redeem evaluation or MINIMALDATA. -/
theorem oversized_redeem (f : CoreVerificationFlags) (ctx : TxContext)
    (oracles : SignatureVersion → ByteArray → CryptoOracle) (args : Witness) (redeem : ByteArray)
    (width : ∀ b ∈ args ++ [redeem], b.size < 65536)
    (source : (serializeArguments args ++ Psbt.pushData redeem).size ≤ 10000)
    {s : Stack} (prior : pushStack f.script.minimalData [] args = .ok s) (large : redeem.size > 520) :
    executeCoreScript f ctx oracles { scriptBytes := serializeArguments args ++ Psbt.pushData redeem } =
      .error (.script .pushSize) := by
  have bytes : serializeArguments (args ++ [redeem]) = serializeArguments args ++ Psbt.pushData redeem := by
    rw [append_arguments]; simp [serializeArguments]
  rw [← bytes, execute_scriptSig _ _ _ _ width, bytes, if_neg (Nat.not_lt.mpr source), pushStack_append, prior]
  simp [Except.bind, pushStack, large]

end LeanMiniscript.Psbt.LegacyScriptSig
