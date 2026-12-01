import LeanMiniscript.Extraction.LegacyCompiledFragmentProofs
import LeanMiniscript.Extraction.LegacySpendObligations
import LeanMiniscript.Extraction.BoundaryByteProofs
import LeanMiniscript.Extraction.TransactionOracleTrace

namespace LeanMiniscript.Miniscript.Legacy
open LeanMiniscript.Script LeanMiniscript.Bitcoin LeanMiniscript.Extraction

private def SafeHead : Script → Prop
  | [] => False
  | h :: _ => h ≠ .op .OP_HASH160

private theorem appendHead {s : Script} (h : SafeHead s) (r : Script) : SafeHead (s ++ r) := by
  cases s <;> simp_all [SafeHead]

private theorem verifyHead {s v : Script} (h : Bip379VerifyCompilation s v) (safe : SafeHead s) : SafeHead v := by
  cases h with
  | nil => contradiction
  | equal init | checkSig init | checkMultiSig init | numEqual init | fallback init _ =>
    cases init <;> simp_all [SafeHead]

private theorem safeHead (hash : PubKey → Hash160) (f : CoreFragment) : SafeHead (compileWithKeyHash hash f) := by
  cases f with
  | and_v x y => exact appendHead (safeHead hash x) _
  | and_b x y | or_b x y => exact appendHead (appendHead (safeHead hash x) _) _
  | or_c x y | or_d x y => exact appendHead (appendHead (appendHead (safeHead hash x) _) _) _
  | andor x y z => exact appendHead (appendHead (appendHead (appendHead (appendHead (safeHead hash x) _) _) _) _) _
  | c x | n x => exact appendHead (safeHead hash x) _
  | v x => exact verifyHead (compileVerify_conforms _) (safeHead hash x)
  | thresh k xs =>
    cases xs with
    | nil => simp [compileWithKeyHash, compileThreshWithKeyHash, SafeHead]
    | cons x xs => exact appendHead (appendHead (safeHead hash x) _) _
  | multi_a k keys => cases keys <;> simp [compileWithKeyHash, compileCheckSigAdd, SafeHead]
  | _ => simp [compileWithKeyHash, SafeHead]
termination_by sizeOf f
decreasing_by all_goals simp_wf <;> omega

private def isOp : ScriptElement → Bool
  | .op _ => true
  | _ => false

private theorem verifyOpcode {s v : Script} (h : Bip379VerifyCompilation s v) : v.any isOp = true := by
  cases h <;> simp [isOp]

/-- Two or more literal-only pushes cannot be a typed fragment. In an
and_v the left child has type V, which guarantees an opcode. -/
private theorem opShape {ctx f ty} (typed : HasType ctx f ty) (hash : PubKey → Hash160) :
    let s := compileWithKeyHash hash f
    (s.any isOp = true ∨ s.length ≤ 1) ∧ (ty.base = .V → s.any isOp = true) := by
  cases typed <;> simp only
  case and_v first _ _ =>
    have op := (opShape first hash).2 rfl
    simp [compileWithKeyHash, op]
  case v_wrap x _ h =>
    have op := verifyOpcode (compileVerify_conforms (compileWithKeyHash hash x))
    simp [compileWithKeyHash, op]
  all_goals simp [compileWithKeyHash, isOp]
termination_by sizeOf f
decreasing_by simp_wf; omega

private theorem hashByte (op : Opcode) : opcodeByte op = 0xa9 ↔ op = .OP_HASH160 := by cases op <;> decide

private theorem hashOpcode {el : ScriptElement} (h : (CoreRawInstruction.mk 0xa9 ByteArray.empty 1).Encodes el) :
    el = .op .OP_HASH160 := by
  cases el with
  | op op => exact congrArg ScriptElement.op ((hashByte op).mp h.1.symm)
  | _ => exact False.elim h

private theorem readEntry {b : ByteArray} {pos : Nat} {s : Script} {el : ScriptElement} {i : CoreRawInstruction}
    (enc : CoreTapscriptEncoding b pos (el :: s)) (read : readCoreRawInstruction b pos = .ok i) :
    i.Encodes el ∧ CoreTapscriptEncoding b i.nextOffset s := by
  simp only [CoreTapscriptEncoding, read] at enc
  exact enc.2.2

private theorem noP2sh {b s} (enc : CoreTapscriptEncoding b 0 s) (safe : SafeHead s) : coreScriptIsP2SH b = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨size,first,_,_⟩ := (VerifyBoundary.p2sh_iff b).mp yes
  have pos : 0 < b.size := by omega
  have byte : b[0]! = 0xa9 := by simpa only [getElem?_pos b 0 pos, getElem!_pos b 0 pos, Option.some.injEq] using first
  have read : readCoreRawInstruction b 0 = .ok ⟨0xa9, ByteArray.empty, 1⟩ := by
    simp [readCoreRawInstruction, byte, Nat.not_le.mpr pos]; rfl
  cases s with
  | nil => exact safe
  | cons h tail => exact safe (hashOpcode (readEntry enc read).1)

private theorem lowLiteral {i : CoreRawInstruction} {el : ScriptElement} (h : i.Encodes el)
    (low : i.opcode.toNat ≤ 0x60) : isOp el = false := by
  cases el with
  | op op => rw [h.1] at low; exact False.elim ((Nat.not_lt.mpr low) (opcodeByte_modeled op).1)
  | _ => rfl

private theorem noProgram {b s} (enc : CoreTapscriptEncoding b 0 s)
    (shape : s.any isOp = true ∨ s.length ≤ 1) : decodeCoreWitnessProgram? b = none := by
  rw [VerifyBoundary.program_eq]
  unfold VerifyBoundary.program?
  split
  · rename_i header
    obtain ⟨lo, hi, width⟩ := header
    have first (op : UInt8) (value : b[0]! = op) (version : op.toNat = 0 ∨ 81 ≤ op.toNat ∧ op.toNat ≤ 96) :
        ∃ i, readCoreRawInstruction b 0 = .ok i ∧ i.nextOffset = 1 ∧ i.opcode.toNat ≤ 96 := by
      rcases version with zero | num
      · refine ⟨⟨op, b.extract 1 1, 1⟩, ?_, rfl, by change op.toNat ≤ 96; omega⟩
        · simp [readCoreRawInstruction, value, zero, show ¬b.size ≤ 0 by omega, show ¬b.size < 1 by omega, pure, Except.pure]
      · refine ⟨⟨op, ByteArray.empty, 1⟩, ?_, rfl, num.2⟩
        simp [readCoreRawInstruction, value, show ¬b.size ≤ 0 by omega, show 78 < op.toNat by omega, pure, Except.pure]
    have impossible (version : b[0]!.toNat = 0 ∨ 81 ≤ b[0]!.toNat ∧ b[0]!.toNat ≤ 96) : False := by
      obtain ⟨i, r, next, low⟩ := first _ rfl version
      have val : b[1]!.toNat ≤ 40 := by omega
      have read : readCoreRawInstruction b 1 = .ok ⟨b[1]!, b.extract 2 b.size, b.size⟩ := by
        simp [readCoreRawInstruction, show ¬b.size ≤ 1 by omega, show ¬78 < b[1]!.toNat by omega,
          show b[1]!.toNat ≤ 75 by omega, show ¬b.size < 2 by omega,
          show 2 + b[1]!.toNat = b.size by omega, pure, Except.pure]
      cases s with
      | nil => change 0 = b.size at enc; omega
      | cons a rest =>
        obtain ⟨aEnc, tail⟩ := readEntry enc r
        rw [next] at tail
        cases rest with
        | nil => change 1 = b.size at tail; omega
        | cons c rest =>
          obtain ⟨cEnc, stop⟩ := readEntry tail read
          have empty : rest = [] := by
            cases rest with
            | nil => rfl
            | cons e es =>
              have impossible := stop.length_bound
              simp at impossible
          subst rest
          simp [lowLiteral aEnc low, lowLiteral cEnc (by exact Nat.le_trans val (by decide))] at shape
    dsimp only
    split
    · exact (impossible (.inl (by assumption))).elim
    split
    · exact (impossible (.inr (by assumption))).elim
    · rfl
  · rfl

theorem ordinary_output {t f} (c : Compiled t f) :
    decodeCoreWitnessProgram? c.bytes = none ∧ coreScriptIsP2SH c.bytes = false := by
  have enc := CoreTapscriptEncoding.of_serializeScript _ _ (fun el mem => by
    have := compiled_push_bound c.allowed el mem; omega) c.serialized
  exact ⟨noProgram enc (opShape c.typed concreteKeyHash).1, noP2sh enc (safeHead concreteKeyHash f)⟩

/-- Canonical scriptSig execution reduces to the entire concrete BASE
fragment, for both bare and P2SH throughout the checked profile. -/
theorem compiled_spend_verdict {t f} (s : Spend t f) (key : CoreKeyPathChecker)
    (args : Witness) (fr : s.Framed args) (sh : t = .p2sh → s.flags.p2sh = true) :
    s.verdict key args =
      (evaluateScriptCodeRuntime (s.oracles .base) s.compiled.bytes 0 0 (compileConcrete f)
        {stack := args.reverse, altStack := [], weight := 0} s.flags.script s.context).bind (stackVerdict s.flags) := by
  obtain ⟨native, p2sh⟩ := ordinary_output s.compiled
  rw [Spend.verdict, Spend.scriptSig, canonical_base_verdict _ _ _ _ _ _ _ fr.1 native (fun _ => p2sh)
    (fun h => ⟨sh h, fr.2 h, rfl⟩), compiled_base_execution]
  rfl

/-- Execute a child in its parent's scriptCode. Both stacks, conditionals and
operation charges survive a child boundary. -/
def runSegment (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext) :
    Script → RuntimeState → Except CoreVerificationError RuntimeState
  | [], state => .ok state
  | el :: rest, state =>
    match runtimeStep o el state flags ctx with
    | .error e => .error (.script e)
    | .ok next => runSegment o flags ctx rest next

theorem runSegment_append (o : ScriptCodeOracles) (flags : ScriptFlags) (ctx : TxContext)
    (left right : Script) (st : RuntimeState) :
    runSegment o flags ctx (left ++ right) st =
      (runSegment o flags ctx left st).bind (runSegment o flags ctx right) := by
  induction left generalizing st with
  | nil => rfl
  | cons e es ih =>
    cases step : runtimeStep o e st flags ctx <;> simp [runSegment, step, ih, Except.bind]

def finishSegment (st : RuntimeState) : Except CoreVerificationError Stack :=
  if st.conditions.isEmpty then .ok st.stack else .error (.script .unbalancedConditional)

private theorem encodedSegment (family : ByteArray → CryptoOracle) (b : ByteArray)
    (flags : ScriptFlags) (ctx : TxContext) (script : Script) (pos ip : Nat)
    (enc : CoreTapscriptEncoding b pos script) (state : RuntimeState) :
    evaluateScriptCodeRuntime family b ip 0 script state flags ctx =
      (runSegment ⟨family,b⟩ flags ctx script state).bind finishSegment := by
  induction script generalizing ip pos state with
  | nil => rfl
  | cons el rest ih =>
    cases read : readCoreRawInstruction b pos with
    | error => simp [CoreTapscriptEncoding, read] at enc
    | ok entry =>
      obtain ⟨head, tail⟩ := readEntry enc read
      have next := fun st => ih entry.nextOffset (ip+1) tail st
      cases el with
      | codeSeparator => exact head.elim
      | _ =>
        simp only [evaluateScriptCodeRuntime, ByteArray.extract_zero_size, runSegment]
        split <;> simp_all [Except.bind]

/-- Use the mathematical transaction oracle at every signature-deletion
result. A segment can start or end inside a conditional, and EOF checks the
condition stack after the last segment. -/
theorem compiled_segment_verdict {t f} (s : Spend t f) (key : CoreKeyPathChecker)
    (args : Witness) (fr : s.Framed args) (sh : t = .p2sh → s.flags.p2sh = true) :
    s.verdict key args =
      ((runSegment ⟨TransactionOracleTrace.spec s.tx s.i.val s.amount .base, s.compiled.bytes⟩
        s.flags.script s.context (compileConcrete f) {stack := args.reverse, altStack := [], weight := 0}).bind
        finishSegment).bind (stackVerdict s.flags) := by
  rw [compiled_spend_verdict s key args fr sh]
  have enc := CoreTapscriptEncoding.of_serializeScript _ _ (fun el mem => by
    have := compiled_push_bound s.compiled.allowed el mem; omega) s.compiled.serialized
  unfold Spend.oracles
  rw [TransactionOracleTrace.family_eq_spec, encodedSegment _ _ _ _ _ 0 0 enc]

end LeanMiniscript.Miniscript.Legacy
