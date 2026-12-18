import LeanMiniscript.Bitcoin.SigOpCost

/-!
# Proofs for Transaction and Block Sigop Cost Accounting

Proves:
1. Exact equivalence between `getSigOpCount` and an independent declarative
   specification over decoded opcode lists (`getSigOpCount_eq_spec`),
   monotonicity of accurate vs inaccurate counting
   (`getSigOpCount_accurate_le_inaccurate`), and the linear byte bound
   (`getSigOpCount_le_bound`).
2. Exact characterization and upper bound for P2SH redeem-script sigop
   counting (`lastPushOfPushOnly_isSome_eq`, `getP2SHSigOpCount_eq`,
   `getP2SHSigOpCount_cases`, `getP2SHSigOpCount_le_bound`).
3. Branch characterizations of witness-program sigop counting
   (`witnessSigOps_p2wpkh`, `witnessSigOps_p2wsh`, `witnessSigOps_taproot_zero`,
   `witnessSigOps_no_flag_zero`, `countWitnessSigOps_native`,
   `countWitnessSigOps_p2sh_wrapped`).
4. Exact transaction cost decomposition, prevout-completeness checked entry
   points (`getTransactionSigOpCost?_eq_some_iff`,
   `getTransactionSigOpCost?_none_of_missing_prevouts`,
   `getBlockSigOpCost?_eq_some_iff`, `blockSigOpCostOk_iff`), flag monotonicity,
   witness discount theorems (P2WPKH `1` vs P2PKH `4` vs Taproot `0`; P2WSH vs
   P2SH 4x ratio), and block additivity / limit preservation under transaction
   removal.
5. Kernel-checked concrete test vectors, including the missing-prevout
   regression test (`blockSigOpCostOk_false_of_missing_prevouts`), with no
   `native_decide` and standard axioms only.
-/

namespace LeanMiniscript.Bitcoin.SigOpCost

open LeanMiniscript.Bitcoin LeanMiniscript.Script LeanMiniscript.Extraction

/-! ## Section 1: Low-level `readCoreRawInstruction` & `ByteArray` helpers -/

private theorem readCoreRawInstruction_bounds {bytes : ByteArray} {offset : Nat}
    {inst : CoreRawInstruction}
    (h : readCoreRawInstruction bytes offset = .ok inst) :
    offset < bytes.size ∧ offset < inst.nextOffset ∧ inst.nextOffset ≤ bytes.size := by
  unfold readCoreRawInstruction at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (cases h; refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega)

private theorem readCoreRawInstruction_payload_size_le {bytes : ByteArray} {offset : Nat}
    {inst : CoreRawInstruction}
    (h : readCoreRawInstruction bytes offset = .ok inst) :
    inst.payload.size ≤ bytes.size := by
  unfold readCoreRawInstruction at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' (split at h)
  all_goals first
    | (cases h; done)
    | (cases h; simp only [ByteArray.size_empty]; omega)
    | (cases h; simp only [ByteArray.size_extract]; omega)

private theorem byteArray_getElem_append_left (a b : ByteArray) {i : Nat}
    (h : i < a.size) (h' : i < (a ++ b).size) :
    (a ++ b)[i]'h' = a[i]'h := by
  rw [ByteArray.getElem_eq_getElem_data, ByteArray.getElem_eq_getElem_data]
  simp only [ByteArray.data_append]
  exact Array.getElem_append_left h

private theorem byteArray_getElem_append_right (a b : ByteArray) {i : Nat}
    (h : a.size ≤ i) (h' : i < (a ++ b).size) :
    (a ++ b)[i]'h' = b[i - a.size]'(by have := ByteArray.size_append (a := a) (b := b); omega) := by
  rw [ByteArray.getElem_eq_getElem_data, ByteArray.getElem_eq_getElem_data]
  simp only [ByteArray.data_append]
  exact Array.getElem_append_right h

private theorem byteArray_extract_cons_append (b : UInt8) (bs : ByteArray) :
    ((⟨#[b]⟩ : ByteArray) ++ bs).extract 1 (1 + bs.size) = bs := by
  ext i hi hi₂
  · simp only [ByteArray.size_data, ByteArray.size_extract, ByteArray.size_append]
    change min (1 + bs.size) (1 + bs.size) - 1 = bs.size
    omega
  · rw [← ByteArray.getElem_eq_getElem_data, ← ByteArray.getElem_eq_getElem_data,
      ByteArray.getElem_extract]
    have hlt : 1 + i < ((⟨#[b]⟩ : ByteArray) ++ bs).size := by
      simp only [ByteArray.size_append]
      change 1 + i < 1 + bs.data.size
      omega
    rw [byteArray_getElem_append_right ⟨#[b]⟩ bs (by change 1 ≤ 1 + i; omega) hlt]
    congr 1
    change 1 + i - 1 = i
    omega

private theorem byteArray_extract_two_append (b0 b1 : UInt8) (bs : ByteArray) :
    ((⟨#[b0, b1]⟩ : ByteArray) ++ bs).extract 2 (2 + bs.size) = bs := by
  ext i hi hi₂
  · simp only [ByteArray.size_data, ByteArray.size_extract, ByteArray.size_append]
    change min (2 + bs.size) (2 + bs.size) - 2 = bs.size
    omega
  · rw [← ByteArray.getElem_eq_getElem_data, ← ByteArray.getElem_eq_getElem_data,
      ByteArray.getElem_extract]
    have hlt : 2 + i < ((⟨#[b0, b1]⟩ : ByteArray) ++ bs).size := by
      simp only [ByteArray.size_append]
      change 2 + i < 2 + bs.data.size
      omega
    rw [byteArray_getElem_append_right ⟨#[b0, b1]⟩ bs (by change 2 ≤ 2 + i; omega) hlt]
    congr 1
    change 2 + i - 2 = i
    omega

/-! ## Section 2: Declarative Opcode-List Spec & `getSigOpCount` Proofs -/

/-- Independently decode the sequence of opcodes visited by Bitcoin Core's
`GetOp` from `pos` onward, stopping at script end or on the first malformed
push. -/
def decodeOpcodesFrom (script : ByteArray) (pos : Nat) : List UInt8 :=
  if pos < script.size then
    match h : readCoreRawInstruction script pos with
    | .error _ => []
    | .ok inst =>
        have : inst.nextOffset > pos := (readCoreRawInstruction_bounds h).2.1
        inst.opcode :: decodeOpcodesFrom script inst.nextOffset
  else []
termination_by script.size - pos
decreasing_by omega

/-- Full decoded opcode list of `script` starting at offset `0`. -/
def decodeOpcodes (script : ByteArray) : List UInt8 :=
  decodeOpcodesFrom script 0

/-- Declarative sigop count over a decoded list of opcodes, tracking the
immediately preceding opcode. -/
def specSigOpCountFrom (accurate : Bool) (lastOpcode : UInt8) : List UInt8 → Nat
  | [] => 0
  | op :: rest => sigOpContribution accurate lastOpcode op + specSigOpCountFrom accurate op rest

/-- Declarative sigop count specification initialized with `OP_INVALIDOPCODE` (`0xff`). -/
def specSigOpCount (accurate : Bool) (ops : List UInt8) : Nat :=
  specSigOpCountFrom accurate 0xff ops

private theorem getSigOpCountLoop_eq_spec (accurate : Bool) (script : ByteArray)
    (fuel offset : Nat) (lastOpcode : UInt8) (acc : Nat)
    (hfuel : script.size - offset < fuel) :
    getSigOpCountLoop accurate script fuel offset lastOpcode acc =
      acc + specSigOpCountFrom accurate lastOpcode (decodeOpcodesFrom script offset) := by
  induction fuel generalizing offset lastOpcode acc with
  | zero => omega
  | succ fuel ih =>
    rw [getSigOpCountLoop, decodeOpcodesFrom]
    by_cases hlt : offset < script.size
    · have hge : ¬ offset ≥ script.size := by omega
      simp only [hge, hlt, ↓reduceIte]
      cases hread : readCoreRawInstruction script offset with
      | error e =>
        simp [specSigOpCountFrom]
      | ok inst =>
        dsimp only
        obtain ⟨_, hadv, hle⟩ := readCoreRawInstruction_bounds hread
        rw [ih inst.nextOffset inst.opcode
          (acc + sigOpContribution accurate lastOpcode inst.opcode) (by omega)]
        simp [specSigOpCountFrom, Nat.add_assoc]
    · have hge : offset ≥ script.size := by omega
      simp [hge, hlt, specSigOpCountFrom]

/-- Exact equivalence between the executable `getSigOpCount` loop and the
declarative specification over decoded opcode lists. -/
theorem getSigOpCount_eq_spec (accurate : Bool) (script : ByteArray) :
    getSigOpCount accurate script = specSigOpCount accurate (decodeOpcodes script) := by
  unfold getSigOpCount specSigOpCount decodeOpcodes
  rw [getSigOpCountLoop_eq_spec accurate script (script.size + 1) 0 0xff 0 (by omega)]
  simp

theorem getSigOpCount_empty (accurate : Bool) :
    getSigOpCount accurate ByteArray.empty = 0 := by
  simp [getSigOpCount, getSigOpCountLoop]

theorem sigOpContribution_accurate_le_inaccurate (lastOpcode opcode : UInt8) :
    sigOpContribution true lastOpcode opcode ≤ sigOpContribution false lastOpcode opcode := by
  unfold sigOpContribution maxPubKeysPerMultisig
  split
  · exact Nat.le_refl _
  · split
    · by_cases h1 : 0x51 ≤ lastOpcode.toNat
      · by_cases h2 : lastOpcode.toNat ≤ 0x60
        · simp [h1, h2]; omega
        · simp [h1, h2]
      · simp [h1]
    · exact Nat.le_refl _

theorem specSigOpCountFrom_accurate_le_inaccurate (lastOpcode : UInt8) (ops : List UInt8) :
    specSigOpCountFrom true lastOpcode ops ≤ specSigOpCountFrom false lastOpcode ops := by
  induction ops generalizing lastOpcode with
  | nil => simp [specSigOpCountFrom]
  | cons op rest ih =>
    simp only [specSigOpCountFrom]
    exact Nat.add_le_add (sigOpContribution_accurate_le_inaccurate lastOpcode op) (ih op)

/-- Accurate sigop counting never exceeds inaccurate sigop counting for any script. -/
theorem getSigOpCount_accurate_le_inaccurate (script : ByteArray) :
    getSigOpCount true script ≤ getSigOpCount false script := by
  rw [getSigOpCount_eq_spec true, getSigOpCount_eq_spec false]
  exact specSigOpCountFrom_accurate_le_inaccurate 0xff (decodeOpcodes script)

theorem sigOpContribution_le_max (accurate : Bool) (lastOpcode opcode : UInt8) :
    sigOpContribution accurate lastOpcode opcode ≤ maxPubKeysPerMultisig := by
  unfold sigOpContribution maxPubKeysPerMultisig
  split
  · omega
  · split
    · split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      · exact Nat.le_refl _
    · omega

theorem specSigOpCountFrom_le_bound (accurate : Bool) (lastOpcode : UInt8) (ops : List UInt8) :
    specSigOpCountFrom accurate lastOpcode ops ≤ maxPubKeysPerMultisig * ops.length := by
  induction ops generalizing lastOpcode with
  | nil => simp [specSigOpCountFrom]
  | cons op rest ih =>
    simp only [specSigOpCountFrom, List.length_cons, Nat.mul_succ]
    have h1 := sigOpContribution_le_max accurate lastOpcode op
    have h2 := ih op
    omega

theorem decodeOpcodesFrom_length_le (script : ByteArray) (pos : Nat) :
    (decodeOpcodesFrom script pos).length ≤ script.size - pos := by
  rw [decodeOpcodesFrom]
  by_cases hlt : pos < script.size
  · simp only [hlt, ↓reduceIte]
    split
    · simp
    · rename_i inst hread
      obtain ⟨_, hadv, hle⟩ := readCoreRawInstruction_bounds hread
      simp only [List.length_cons]
      have ih := decodeOpcodesFrom_length_le script inst.nextOffset
      omega
  · simp [hlt]
termination_by script.size - pos
decreasing_by omega

theorem decodeOpcodes_length_le (script : ByteArray) :
    (decodeOpcodes script).length ≤ script.size := by
  simpa [decodeOpcodes] using decodeOpcodesFrom_length_le script 0

/-- Every script of length `n` contributes at most `20 * n` sigops. -/
theorem getSigOpCount_le_bound (accurate : Bool) (script : ByteArray) :
    getSigOpCount accurate script ≤ 20 * script.size := by
  rw [getSigOpCount_eq_spec]
  calc
    specSigOpCount accurate (decodeOpcodes script)
        ≤ maxPubKeysPerMultisig * (decodeOpcodes script).length :=
          specSigOpCountFrom_le_bound accurate 0xff (decodeOpcodes script)
    _ ≤ maxPubKeysPerMultisig * script.size :=
          Nat.mul_le_mul_left maxPubKeysPerMultisig (decodeOpcodes_length_le script)

/-! ## Section 3: P2SH SigOp Counting Proofs -/

private theorem lastPushLoop_isSome_eq_scan (bytes : ByteArray) (fuel offset : Nat)
    (lastData : ByteArray) (hfuel : bytes.size - offset < fuel) :
    (lastPushLoop bytes fuel offset lastData).isSome = CorePushOnly.scan bytes fuel offset := by
  induction fuel generalizing offset lastData with
  | zero => omega
  | succ fuel ih =>
    rw [lastPushLoop, CorePushOnly.scan]
    by_cases hge : offset ≥ bytes.size
    · simp [hge]
    · simp only [hge, ↓reduceIte]
      cases hread : readCoreRawInstruction bytes offset with
      | error e => simp
      | ok inst =>
        obtain ⟨_, hadv, hle⟩ := readCoreRawInstruction_bounds hread
        by_cases hgt : inst.opcode.toNat > 0x60
        · have hnotle : ¬ inst.opcode.toNat ≤ 0x60 := by omega
          simp [hgt, hnotle]
        · have hle60 : inst.opcode.toNat ≤ 0x60 := by omega
          simp only [hgt, ↓reduceIte, hle60, decide_true, Bool.true_and]
          exact ih inst.nextOffset inst.payload (by omega)

/-- `lastPushOfPushOnly?` succeeds if and only if `coreScriptIsPushOnly` holds. -/
theorem lastPushOfPushOnly_isSome_eq (scriptSig : ByteArray) :
    (lastPushOfPushOnly? scriptSig).isSome = coreScriptIsPushOnly scriptSig :=
  lastPushLoop_isSome_eq_scan scriptSig (scriptSig.size + 1) 0 ByteArray.empty (by omega)

theorem lastPushOfPushOnly_none_iff (scriptSig : ByteArray) :
    lastPushOfPushOnly? scriptSig = none ↔ coreScriptIsPushOnly scriptSig = false := by
  rw [← lastPushOfPushOnly_isSome_eq]
  cases lastPushOfPushOnly? scriptSig <;> simp

private theorem lastPushLoop_size_le (bytes : ByteArray) (fuel offset : Nat)
    (lastData redeem : ByteArray)
    (hlast : lastData.size ≤ bytes.size)
    (hres : lastPushLoop bytes fuel offset lastData = some redeem) :
    redeem.size ≤ bytes.size := by
  induction fuel generalizing offset lastData with
  | zero => simp [lastPushLoop] at hres
  | succ fuel ih =>
    rw [lastPushLoop] at hres
    by_cases hge : offset ≥ bytes.size
    · simp only [hge, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      exact hlast
    · simp only [hge, ↓reduceIte] at hres
      cases hread : readCoreRawInstruction bytes offset with
      | error e => simp [hread] at hres
      | ok inst =>
        simp only [hread] at hres
        split at hres
        · contradiction
        · exact ih inst.nextOffset inst.payload (readCoreRawInstruction_payload_size_le hread) hres

theorem lastPushOfPushOnly_size_le {scriptSig redeemScript : ByteArray}
    (h : lastPushOfPushOnly? scriptSig = some redeemScript) :
    redeemScript.size ≤ scriptSig.size :=
  lastPushLoop_size_le scriptSig (scriptSig.size + 1) 0 ByteArray.empty redeemScript (by simp) h

/-- Exact characterization of `getP2SHSigOpCount` in terms of `lastPushOfPushOnly?`. -/
theorem getP2SHSigOpCount_eq (scriptSig : ByteArray) :
    getP2SHSigOpCount scriptSig =
      match lastPushOfPushOnly? scriptSig with
      | some redeemScript => getSigOpCount true redeemScript
      | none => 0 := rfl

theorem getP2SHSigOpCount_of_some {scriptSig redeemScript : ByteArray}
    (h : lastPushOfPushOnly? scriptSig = some redeemScript) :
    getP2SHSigOpCount scriptSig = getSigOpCount true redeemScript := by
  simp [getP2SHSigOpCount, h]

theorem getP2SHSigOpCount_of_not_pushOnly {scriptSig : ByteArray}
    (h : coreScriptIsPushOnly scriptSig = false) :
    getP2SHSigOpCount scriptSig = 0 := by
  rw [getP2SHSigOpCount, (lastPushOfPushOnly_none_iff scriptSig).mpr h]

/-- Dichotomy characterization of `getP2SHSigOpCount` linked directly to
`coreScriptIsPushOnly`. -/
theorem getP2SHSigOpCount_cases (scriptSig : ByteArray) :
    (coreScriptIsPushOnly scriptSig = false ∧ getP2SHSigOpCount scriptSig = 0) ∨
    (coreScriptIsPushOnly scriptSig = true ∧
      ∃ redeemScript, lastPushOfPushOnly? scriptSig = some redeemScript ∧
        getP2SHSigOpCount scriptSig = getSigOpCount true redeemScript) := by
  cases h : lastPushOfPushOnly? scriptSig with
  | none =>
    left
    exact ⟨(lastPushOfPushOnly_none_iff scriptSig).mp h, by simp [getP2SHSigOpCount, h]⟩
  | some redeem =>
    right
    have hpo : coreScriptIsPushOnly scriptSig = true := by
      rw [← lastPushOfPushOnly_isSome_eq, h]; rfl
    exact ⟨hpo, redeem, rfl, by simp [getP2SHSigOpCount, h]⟩

theorem getP2SHSigOpCount_empty :
    getP2SHSigOpCount ByteArray.empty = 0 := by
  simp [getP2SHSigOpCount, lastPushOfPushOnly?, lastPushLoop, getSigOpCount_empty]

/-- Upper bound: P2SH redeem-script sigops never exceed `20 * scriptSig.size`. -/
theorem getP2SHSigOpCount_le_bound (scriptSig : ByteArray) :
    getP2SHSigOpCount scriptSig ≤ 20 * scriptSig.size := by
  cases h : lastPushOfPushOnly? scriptSig with
  | none =>
    simp [getP2SHSigOpCount, h]
  | some redeem =>
    rw [getP2SHSigOpCount_of_some h]
    calc
      getSigOpCount true redeem ≤ 20 * redeem.size := getSigOpCount_le_bound true redeem
      _ ≤ 20 * scriptSig.size := Nat.mul_le_mul_left 20 (lastPushOfPushOnly_size_le h)

/-- Helper: a single direct push of `data` (`data.size ≤ 75`) decodes via
`lastPushOfPushOnly?` to `some data`. -/
theorem lastPushOfPushOnly_directPush (data : ByteArray) (hsize : data.size ≤ 75) :
    lastPushOfPushOnly? (⟨#[UInt8.ofNat data.size]⟩ ++ data) = some data := by
  let b : ByteArray := ⟨#[UInt8.ofNat data.size]⟩ ++ data
  have hbsize : b.size = 1 + data.size := by
    simp only [b, ByteArray.size_append]
    rfl
  have hb0 : b[0]! = UInt8.ofNat data.size := by
    have h0 : 0 < b.size := by omega
    rw [getElem!_pos b 0 h0]
    exact byteArray_getElem_append_left ⟨#[UInt8.ofNat data.size]⟩ data (by change 0 < 1; omega) h0
  have hb0nat : (UInt8.ofNat data.size).toNat = data.size := by
    simp only [UInt8.toNat_ofNat']
    omega
  have hread : readCoreRawInstruction b 0 = .ok ⟨UInt8.ofNat data.size, data, 1 + data.size⟩ := by
    unfold readCoreRawInstruction
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    have h1 : ¬ 0 ≥ b.size := by omega
    have h2 : ¬ data.size > 0x4e := by omega
    have h3 : ¬ 0 + 1 + 0 > b.size := by omega
    have h4 : ¬ 0 + 1 + 0 + data.size > b.size := by omega
    simp only [h1, ↓reduceIte, hb0, hb0nat, h2, hsize, h3, h4, beq_self_eq_true, Nat.zero_add,
      Nat.add_zero]
    congr 1
    exact congrArg (CoreRawInstruction.mk (UInt8.ofNat data.size) · (1 + data.size))
      (byteArray_extract_cons_append (UInt8.ofNat data.size) data)
  change lastPushLoop b (b.size + 1) 0 ByteArray.empty = some data
  rw [hbsize]
  simp only [lastPushLoop, hbsize, show ¬ 0 ≥ 1 + data.size by omega, ↓reduceIte,
    hread, hb0nat, show ¬ data.size > 0x60 by omega]
  rw [Nat.add_comm 1 data.size, lastPushLoop]
  have hdone : data.size + 1 ≥ b.size := by omega
  simp [hdone]

/-! ## Section 4: Witness Program SigOp Counting Proofs -/

/-- No P2SH `scriptPubKey` (`OP_HASH160 <20> OP_EQUAL`) is a native witness program. -/
theorem decodeCoreWitnessProgram_of_p2sh_none {scriptPubKey : ByteArray}
    (hp2sh : coreScriptIsP2SH scriptPubKey = true) :
    decodeCoreWitnessProgram? scriptPubKey = none := by
  simp only [coreScriptIsP2SH, Bool.and_eq_true, beq_iff_eq] at hp2sh
  obtain ⟨⟨⟨hsize, h0⟩, _⟩, _⟩ := hp2sh
  unfold decodeCoreWitnessProgram?
  have h0' : scriptPubKey[0]'(by omega) = 0xa9 := by
    rw [← getElem!_pos scriptPubKey 0 (by omega)]
    exact h0
  have h0nat : (scriptPubKey[0]'(by omega)).toNat = 0xa9 := by
    rw [h0']; rfl
  simp [hsize, h0nat, bind, Option.bind]

/-- Witness-v0 20-byte program (P2WPKH) always contributes exactly `1` sigop. -/
theorem witnessSigOps_p2wpkh (program : ByteArray) (witness : List ByteArray)
    (hsize : program.size = 20) :
    witnessSigOps 0 program witness = 1 := by
  simp [witnessSigOps, hsize]

/-- Witness-v0 32-byte program (P2WSH) with non-empty witness contributes the
accurate sigop count of the final witness element (`witnessScript`). -/
theorem witnessSigOps_p2wsh (program : ByteArray) (args : List ByteArray)
    (witnessScript : ByteArray) (hsize : program.size = 32) :
    witnessSigOps 0 program (args ++ [witnessScript]) = getSigOpCount true witnessScript := by
  simp [witnessSigOps, hsize]

/-- Witness-v0 32-byte program (P2WSH) with an empty witness contributes `0`. -/
theorem witnessSigOps_p2wsh_empty (program : ByteArray) (hsize : program.size = 32) :
    witnessSigOps 0 program [] = 0 := by
  simp [witnessSigOps, hsize]

/-- Witness-v1 (Taproot / BIP341) always contributes `0` legacy/block sigops. -/
theorem witnessSigOps_taproot_zero (program : ByteArray) (witness : List ByteArray) :
    witnessSigOps 1 program witness = 0 := by
  simp [witnessSigOps]

/-- Any witness version other than v0 contributes `0` block sigops. -/
theorem witnessSigOps_version_ne_zero (version : Nat) (program : ByteArray)
    (witness : List ByteArray) (hne : version ≠ 0) :
    witnessSigOps version program witness = 0 := by
  simp [witnessSigOps, hne]

/-- When `VERIFY_WITNESS` is disabled, `countWitnessSigOps` is unconditionally `0`. -/
theorem witnessSigOps_no_flag_zero (scriptSig scriptPubKey : ByteArray)
    (witness : List ByteArray) (flags : CoreVerificationFlags)
    (hflag : flags.witness = false) :
    countWitnessSigOps scriptSig scriptPubKey witness flags = 0 := by
  simp [countWitnessSigOps, hflag]

theorem countWitnessSigOps_native (scriptSig scriptPubKey : ByteArray)
    (witness : List ByteArray) (flags : CoreVerificationFlags)
    (version : Nat) (program : ByteArray)
    (hflag : flags.witness = true)
    (hprog : decodeCoreWitnessProgram? scriptPubKey = some (version, program)) :
    countWitnessSigOps scriptSig scriptPubKey witness flags =
      witnessSigOps version program witness := by
  simp [countWitnessSigOps, hflag, hprog]

theorem decodeCoreWitnessProgram_p2wpkh (keyHash : ByteArray) (hsize : keyHash.size = 20) :
    decodeCoreWitnessProgram? (ScriptBytes.p2wpkh keyHash) = some (0, keyHash) := by
  have hsz : (ScriptBytes.p2wpkh keyHash).size = 22 := by
    simp only [ScriptBytes.p2wpkh, ByteArray.size_append, hsize]
    rfl
  have h0 : (ScriptBytes.p2wpkh keyHash)[0]! = 0x00 := by
    have hlt : 0 < (ScriptBytes.p2wpkh keyHash).size := by omega
    rw [getElem!_pos _ 0 hlt]
    exact byteArray_getElem_append_left ⟨#[0x00, 0x14]⟩ keyHash (by decide) hlt
  have h1 : (ScriptBytes.p2wpkh keyHash)[1]! = 0x14 := by
    have hlt : 1 < (ScriptBytes.p2wpkh keyHash).size := by omega
    rw [getElem!_pos _ 1 hlt]
    exact byteArray_getElem_append_left ⟨#[0x00, 0x14]⟩ keyHash (by decide) hlt
  unfold decodeCoreWitnessProgram?
  simp only [hsz, h0, h1, show (0x00 : UInt8).toNat = 0 by rfl,
    show (0x14 : UInt8).toNat = 20 by rfl, bind, Option.bind]
  change some (0, (ScriptBytes.p2wpkh keyHash).extract 2 22) = some (0, keyHash)
  rw [show (22 : Nat) = 2 + keyHash.size by omega]
  exact congrArg (fun x => some (0, x)) (byteArray_extract_two_append 0x00 0x14 keyHash)

theorem decodeCoreWitnessProgram_p2wsh (scriptHash : ByteArray) (hsize : scriptHash.size = 32) :
    decodeCoreWitnessProgram? (⟨#[0x00, 0x20]⟩ ++ scriptHash) = some (0, scriptHash) := by
  have hsz : ((⟨#[0x00, 0x20]⟩ : ByteArray) ++ scriptHash).size = 34 := by
    simp only [ByteArray.size_append, hsize]
    rfl
  have h0 : ((⟨#[0x00, 0x20]⟩ : ByteArray) ++ scriptHash)[0]! = 0x00 := by
    have hlt : 0 < ((⟨#[0x00, 0x20]⟩ : ByteArray) ++ scriptHash).size := by omega
    rw [getElem!_pos _ 0 hlt]
    exact byteArray_getElem_append_left ⟨#[0x00, 0x20]⟩ scriptHash (by decide) hlt
  have h1 : ((⟨#[0x00, 0x20]⟩ : ByteArray) ++ scriptHash)[1]! = 0x20 := by
    have hlt : 1 < ((⟨#[0x00, 0x20]⟩ : ByteArray) ++ scriptHash).size := by omega
    rw [getElem!_pos _ 1 hlt]
    exact byteArray_getElem_append_left ⟨#[0x00, 0x20]⟩ scriptHash (by decide) hlt
  unfold decodeCoreWitnessProgram?
  simp only [hsz, h0, h1, show (0x00 : UInt8).toNat = 0 by rfl,
    show (0x20 : UInt8).toNat = 32 by rfl, bind, Option.bind]
  change some (0, ((⟨#[0x00, 0x20]⟩ : ByteArray) ++ scriptHash).extract 2 34) = some (0, scriptHash)
  rw [show (34 : Nat) = 2 + scriptHash.size by omega]
  exact congrArg (fun x => some (0, x)) (byteArray_extract_two_append 0x00 0x20 scriptHash)

theorem decodeCoreWitnessProgram_p2tr (xOnlyKey : ByteArray) (hsize : xOnlyKey.size = 32) :
    decodeCoreWitnessProgram? (p2tr xOnlyKey) = some (1, xOnlyKey) := by
  have hsz : (p2tr xOnlyKey).size = 34 := by
    simp only [p2tr, ByteArray.size_append, hsize]
    rfl
  have h0 : (p2tr xOnlyKey)[0]! = 0x51 := by
    have hlt : 0 < (p2tr xOnlyKey).size := by omega
    rw [getElem!_pos _ 0 hlt]
    exact byteArray_getElem_append_left ⟨#[0x51, 0x20]⟩ xOnlyKey (by decide) hlt
  have h1 : (p2tr xOnlyKey)[1]! = 0x20 := by
    have hlt : 1 < (p2tr xOnlyKey).size := by omega
    rw [getElem!_pos _ 1 hlt]
    exact byteArray_getElem_append_left ⟨#[0x51, 0x20]⟩ xOnlyKey (by decide) hlt
  unfold decodeCoreWitnessProgram?
  simp only [hsz, h0, h1, show (0x51 : UInt8).toNat = 81 by rfl,
    show (0x20 : UInt8).toNat = 32 by rfl, bind, Option.bind]
  change some (1, (p2tr xOnlyKey).extract 2 34) = some (1, xOnlyKey)
  rw [show (34 : Nat) = 2 + xOnlyKey.size by omega]
  exact congrArg (fun x => some (1, x)) (byteArray_extract_two_append 0x51 0x20 xOnlyKey)

/-- Native P2WPKH input contributes `1` witness sigop when `VERIFY_WITNESS` is set. -/
theorem countWitnessSigOps_native_p2wpkh (scriptSig keyHash : ByteArray)
    (witness : List ByteArray) (flags : CoreVerificationFlags)
    (hflag : flags.witness = true) (hsize : keyHash.size = 20) :
    countWitnessSigOps scriptSig (ScriptBytes.p2wpkh keyHash) witness flags = 1 := by
  rw [countWitnessSigOps_native scriptSig _ witness flags 0 keyHash hflag
    (decodeCoreWitnessProgram_p2wpkh keyHash hsize)]
  exact witnessSigOps_p2wpkh keyHash witness hsize

/-- Native P2WSH input contributes the accurate sigop count of its witness script. -/
theorem countWitnessSigOps_native_p2wsh (scriptSig scriptHash witnessScript : ByteArray)
    (args : List ByteArray) (flags : CoreVerificationFlags)
    (hflag : flags.witness = true) (hsize : scriptHash.size = 32) :
    countWitnessSigOps scriptSig (⟨#[0x00, 0x20]⟩ ++ scriptHash) (args ++ [witnessScript]) flags =
      getSigOpCount true witnessScript := by
  rw [countWitnessSigOps_native scriptSig _ (args ++ [witnessScript]) flags 0 scriptHash hflag
    (decodeCoreWitnessProgram_p2wsh scriptHash hsize)]
  exact witnessSigOps_p2wsh scriptHash args witnessScript hsize

/-- Native Taproot (witness v1, 32-byte program) contributes `0` witness sigops
under all verification flags. -/
theorem countWitnessSigOps_native_taproot_zero (scriptSig xOnlyKey : ByteArray)
    (witness : List ByteArray) (flags : CoreVerificationFlags)
    (hsize : xOnlyKey.size = 32) :
    countWitnessSigOps scriptSig (p2tr xOnlyKey) witness flags = 0 := by
  cases hw : flags.witness
  · exact witnessSigOps_no_flag_zero scriptSig (p2tr xOnlyKey) witness flags hw
  · rw [countWitnessSigOps_native scriptSig (p2tr xOnlyKey) witness flags 1 xOnlyKey hw
      (decodeCoreWitnessProgram_p2tr xOnlyKey hsize)]
    exact witnessSigOps_taproot_zero xOnlyKey witness

/-- P2SH-wrapped witness program sigop characterization. -/
theorem countWitnessSigOps_p2sh_wrapped (scriptSig scriptPubKey redeemScript : ByteArray)
    (witness : List ByteArray) (flags : CoreVerificationFlags)
    (version : Nat) (program : ByteArray)
    (hwit : flags.witness = true) (hp2sh : flags.p2sh = true)
    (hisp2sh : coreScriptIsP2SH scriptPubKey = true)
    (hpush : lastPushOfPushOnly? scriptSig = some redeemScript)
    (hprog : decodeCoreWitnessProgram? redeemScript = some (version, program)) :
    countWitnessSigOps scriptSig scriptPubKey witness flags =
      witnessSigOps version program witness := by
  simp [countWitnessSigOps, hwit, hp2sh, hisp2sh,
    decodeCoreWitnessProgram_of_p2sh_none hisp2sh, hpush, hprog]

/-! ## Section 5: Transaction & Block SigOp Cost Theorems -/

/-- Exact cost decomposition for coinbase transactions: only `4 * legacy`. -/
theorem getTransactionSigOpCost_coinbase (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags)
    (hcb : isCoinBase tx = true) :
    getTransactionSigOpCost tx prevouts witnesses flags =
      witnessScaleFactor * getLegacySigOpCount tx := by
  simp [getTransactionSigOpCost, hcb]

/-- Exact cost decomposition for non-coinbase transactions. -/
theorem getTransactionSigOpCost_nonCoinbase (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags)
    (hncb : isCoinBase tx = false) :
    getTransactionSigOpCost tx prevouts witnesses flags =
      witnessScaleFactor * getLegacySigOpCount tx +
      (if flags.p2sh then witnessScaleFactor * getP2SHSigOpCountTx tx prevouts else 0) +
      getWitnessSigOpCountTx tx prevouts witnesses flags := by
  simp [getTransactionSigOpCost, hncb]

/-- Exact `4 * legacy + 4 * p2sh + witness` decomposition when `VERIFY_P2SH` is enabled. -/
theorem getTransactionSigOpCost_nonCoinbase_p2sh (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags)
    (hncb : isCoinBase tx = false) (hp2sh : flags.p2sh = true) :
    getTransactionSigOpCost tx prevouts witnesses flags =
      4 * getLegacySigOpCount tx +
      4 * getP2SHSigOpCountTx tx prevouts +
      getWitnessSigOpCountTx tx prevouts witnesses flags := by
  simp [getTransactionSigOpCost, hncb, hp2sh, witnessScaleFactor]

private theorem list_sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle x (List.mem_cons_self ..))
      (ih (fun y hy => hle y (List.mem_cons_of_mem x hy)))

/-- Flag monotonicity of `countWitnessSigOps`: enabling `VERIFY_P2SH` or
`VERIFY_WITNESS` can only increase or preserve witness sigop count. -/
theorem countWitnessSigOps_mono_flags (scriptSig scriptPubKey : ByteArray)
    (witness : List ByteArray) (flags₁ flags₂ : CoreVerificationFlags)
    (hp2sh : flags₁.p2sh = true → flags₂.p2sh = true)
    (hwit : flags₁.witness = true → flags₂.witness = true) :
    countWitnessSigOps scriptSig scriptPubKey witness flags₁ ≤
      countWitnessSigOps scriptSig scriptPubKey witness flags₂ := by
  cases hw1 : flags₁.witness
  · simp [countWitnessSigOps, hw1]
  · have hw2 := hwit hw1
    simp only [countWitnessSigOps, hw1, hw2, Bool.not_true]
    cases decodeCoreWitnessProgram? scriptPubKey with
    | some vp => exact Nat.le_refl _
    | none =>
      cases hp1 : flags₁.p2sh
      · simp
      · have hp2 := hp2sh hp1
        simp [hp2]

/-- Flag monotonicity of `getWitnessSigOpCountTx`. -/
theorem getWitnessSigOpCountTx_mono_flags (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags₁ flags₂ : CoreVerificationFlags)
    (hp2sh : flags₁.p2sh = true → flags₂.p2sh = true)
    (hwit : flags₁.witness = true → flags₂.witness = true) :
    getWitnessSigOpCountTx tx prevouts witnesses flags₁ ≤
      getWitnessSigOpCountTx tx prevouts witnesses flags₂ := by
  unfold getWitnessSigOpCountTx
  split
  · exact Nat.le_refl _
  · apply list_sum_map_le
    intro i _
    cases tx.inputs[i]? <;> cases prevouts[i]?
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact countWitnessSigOps_mono_flags _ _ _ flags₁ flags₂ hp2sh hwit

/-- Flag monotonicity of `getTransactionSigOpCost`: enabling `VERIFY_P2SH` or
`VERIFY_WITNESS` never decreases transaction sigop cost. -/
theorem getTransactionSigOpCost_mono_flags (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags₁ flags₂ : CoreVerificationFlags)
    (hp2sh : flags₁.p2sh = true → flags₂.p2sh = true)
    (hwit : flags₁.witness = true → flags₂.witness = true) :
    getTransactionSigOpCost tx prevouts witnesses flags₁ ≤
      getTransactionSigOpCost tx prevouts witnesses flags₂ := by
  unfold getTransactionSigOpCost
  dsimp only
  split
  · exact Nat.le_refl _
  · have hwitLe := getWitnessSigOpCountTx_mono_flags tx prevouts witnesses flags₁ flags₂ hp2sh hwit
    have hp2shLe :
        (if flags₁.p2sh then witnessScaleFactor * getP2SHSigOpCountTx tx prevouts else 0) ≤
        (if flags₂.p2sh then witnessScaleFactor * getP2SHSigOpCountTx tx prevouts else 0) := by
      cases hp1 : flags₁.p2sh
      · simp
      · simp [hp2sh hp1]
    omega

/-- Flag monotonicity of `getBlockSigOpCost`. -/
theorem getBlockSigOpCost_mono_flags (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags₁ flags₂ : CoreVerificationFlags)
    (hp2sh : flags₁.p2sh = true → flags₂.p2sh = true)
    (hwit : flags₁.witness = true → flags₂.witness = true) :
    getBlockSigOpCost txs prevoutsFor witnessesFor flags₁ ≤
      getBlockSigOpCost txs prevoutsFor witnessesFor flags₂ := by
  unfold getBlockSigOpCost
  apply list_sum_map_le
  intro tx _
  exact getTransactionSigOpCost_mono_flags tx (prevoutsFor tx) (witnessesFor tx)
    flags₁ flags₂ hp2sh hwit

/-! ### Witness Discount Theorems -/

private theorem read_single_byte_high {bytes : ByteArray} {offset : Nat}
    (hlt : offset < bytes.size) (hhi : bytes[offset]!.toNat > 0x4e) :
    readCoreRawInstruction bytes offset = .ok ⟨bytes[offset]!, ByteArray.empty, offset + 1⟩ := by
  unfold readCoreRawInstruction
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have hge : ¬ offset ≥ bytes.size := by omega
  simp [hge, hhi]

private theorem read_direct_push_at {bytes : ByteArray} {offset n : Nat}
    (hlt : offset < bytes.size) (hb : bytes[offset]!.toNat = n)
    (hn : n ≤ 75) (hfit : offset + 1 + n ≤ bytes.size) :
    readCoreRawInstruction bytes offset =
      .ok ⟨bytes[offset]!, bytes.extract (offset + 1) (offset + 1 + n), offset + 1 + n⟩ := by
  unfold readCoreRawInstruction
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have hge : ¬ offset ≥ bytes.size := by omega
  have hnotgt : ¬ n > 0x4e := by omega
  have hfit0 : ¬ offset + 1 + 0 > bytes.size := by omega
  have hfit1 : ¬ offset + 1 + 0 + n > bytes.size := by omega
  simp [hge, hb, hnotgt, hn, hfit0, hfit1]

/-- Any standard 25-byte P2PKH `scriptPubKey` contains exactly `1` legacy sigop
(both accurately and inaccurately). -/
theorem getSigOpCount_p2pkh (accurate : Bool) (keyHash : ByteArray) (hsize : keyHash.size = 20) :
    getSigOpCount accurate (ScriptBytes.p2pkh keyHash) = 1 := by
  let pfx : ByteArray := ⟨#[0x76, 0xa9, 0x14]⟩
  let sfx : ByteArray := ⟨#[0x88, 0xac]⟩
  let mid : ByteArray := pfx ++ keyHash
  let s : ByteArray := mid ++ sfx
  have hs_eq : ScriptBytes.p2pkh keyHash = s := rfl
  have hmid : mid.size = 23 := by
    simp only [mid, pfx, ByteArray.size_append, hsize]
    rfl
  have hsz : s.size = 25 := by
    simp only [s, sfx, ByteArray.size_append, hmid]
    rfl
  have h0 : s[0]! = 0x76 := by
    have hlt : 0 < s.size := by omega
    have hltm : 0 < mid.size := by omega
    rw [getElem!_pos s 0 hlt]
    rw [byteArray_getElem_append_left mid sfx hltm hlt]
    exact byteArray_getElem_append_left pfx keyHash (by decide) hltm
  have h1 : s[1]! = 0xa9 := by
    have hlt : 1 < s.size := by omega
    have hltm : 1 < mid.size := by omega
    rw [getElem!_pos s 1 hlt]
    rw [byteArray_getElem_append_left mid sfx hltm hlt]
    exact byteArray_getElem_append_left pfx keyHash (by decide) hltm
  have h2 : s[2]! = 0x14 := by
    have hlt : 2 < s.size := by omega
    have hltm : 2 < mid.size := by omega
    rw [getElem!_pos s 2 hlt]
    rw [byteArray_getElem_append_left mid sfx hltm hlt]
    exact byteArray_getElem_append_left pfx keyHash (by decide) hltm
  have h23 : s[23]! = 0x88 := by
    have hlt : 23 < s.size := by omega
    rw [getElem!_pos s 23 hlt]
    rw [byteArray_getElem_append_right mid sfx (by omega) hlt]
    simp only [hmid, Nat.sub_self]
    rfl
  have h24 : s[24]! = 0xac := by
    have hlt : 24 < s.size := by omega
    rw [getElem!_pos s 24 hlt]
    rw [byteArray_getElem_append_right mid sfx (by omega) hlt]
    simp only [hmid, show 24 - 23 = 1 by rfl]
    rfl
  have hr0 : readCoreRawInstruction s 0 = .ok ⟨0x76, ByteArray.empty, 1⟩ := by
    simpa [h0] using read_single_byte_high (bytes := s) (offset := 0) (by omega) (by rw [h0]; decide)
  have hr1 : readCoreRawInstruction s 1 = .ok ⟨0xa9, ByteArray.empty, 2⟩ := by
    simpa [h1] using read_single_byte_high (bytes := s) (offset := 1) (by omega) (by rw [h1]; decide)
  have hr2 : readCoreRawInstruction s 2 = .ok ⟨0x14, s.extract 3 23, 23⟩ := by
    simpa [h2] using read_direct_push_at (bytes := s) (offset := 2) (n := 20)
      (by omega) (by rw [h2]; rfl) (by omega) (by omega)
  have hr23 : readCoreRawInstruction s 23 = .ok ⟨0x88, ByteArray.empty, 24⟩ := by
    simpa [h23] using read_single_byte_high (bytes := s) (offset := 23) (by omega) (by rw [h23]; decide)
  have hr24 : readCoreRawInstruction s 24 = .ok ⟨0xac, ByteArray.empty, 25⟩ := by
    simpa [h24] using read_single_byte_high (bytes := s) (offset := 24) (by omega) (by rw [h24]; decide)
  rw [hs_eq]
  change getSigOpCountLoop accurate s (s.size + 1) 0 0xff 0 = 1
  rw [hsz]
  simp only [getSigOpCountLoop, hsz, show ¬ 0 ≥ 25 by omega, show ¬ 1 ≥ 25 by omega,
    show ¬ 2 ≥ 25 by omega, show ¬ 23 ≥ 25 by omega, show ¬ 24 ≥ 25 by omega,
    show 25 ≥ 25 by omega, ↓reduceIte, hr0, hr1, hr2, hr23, hr24, sigOpContribution]
  rfl

/-- Any native P2WPKH `scriptPubKey` (`OP_0 <20-byte hash>`) has `0` legacy sigops. -/
theorem getSigOpCount_p2wpkh (accurate : Bool) (keyHash : ByteArray) (hsize : keyHash.size = 20) :
    getSigOpCount accurate (ScriptBytes.p2wpkh keyHash) = 0 := by
  let s := ScriptBytes.p2wpkh keyHash
  have hsz : s.size = 22 := by
    simp only [s, ScriptBytes.p2wpkh, ByteArray.size_append, hsize]
    rfl
  have h0 : s[0]! = 0x00 := by
    have hlt : 0 < s.size := by omega
    rw [getElem!_pos s 0 hlt]
    exact byteArray_getElem_append_left ⟨#[0x00, 0x14]⟩ keyHash (by decide) hlt
  have h1 : s[1]! = 0x14 := by
    have hlt : 1 < s.size := by omega
    rw [getElem!_pos s 1 hlt]
    exact byteArray_getElem_append_left ⟨#[0x00, 0x14]⟩ keyHash (by decide) hlt
  have hr0 : readCoreRawInstruction s 0 = .ok ⟨0x00, s.extract 1 1, 1⟩ := by
    simpa [h0] using read_direct_push_at (bytes := s) (offset := 0) (n := 0)
      (by omega) (by rw [h0]; rfl) (by omega) (by omega)
  have hr1 : readCoreRawInstruction s 1 = .ok ⟨0x14, s.extract 2 22, 22⟩ := by
    simpa [h1] using read_direct_push_at (bytes := s) (offset := 1) (n := 20)
      (by omega) (by rw [h1]; rfl) (by omega) (by omega)
  change getSigOpCountLoop accurate s (s.size + 1) 0 0xff 0 = 0
  rw [hsz]
  simp only [getSigOpCountLoop, hsz, show ¬ 0 ≥ 22 by omega, show ¬ 1 ≥ 22 by omega,
    show 22 ≥ 22 by omega, ↓reduceIte, hr0, hr1, sigOpContribution]
  rfl

/-- Any native Taproot `scriptPubKey` (`OP_1 <32-byte key>`) has `0` legacy sigops. -/
theorem getSigOpCount_p2tr (accurate : Bool) (xOnlyKey : ByteArray) (hsize : xOnlyKey.size = 32) :
    getSigOpCount accurate (p2tr xOnlyKey) = 0 := by
  let s := p2tr xOnlyKey
  have hsz : s.size = 34 := by
    simp only [s, p2tr, ByteArray.size_append, hsize]
    rfl
  have h0 : s[0]! = 0x51 := by
    have hlt : 0 < s.size := by omega
    rw [getElem!_pos s 0 hlt]
    exact byteArray_getElem_append_left ⟨#[0x51, 0x20]⟩ xOnlyKey (by decide) hlt
  have h1 : s[1]! = 0x20 := by
    have hlt : 1 < s.size := by omega
    rw [getElem!_pos s 1 hlt]
    exact byteArray_getElem_append_left ⟨#[0x51, 0x20]⟩ xOnlyKey (by decide) hlt
  have hr0 : readCoreRawInstruction s 0 = .ok ⟨0x51, ByteArray.empty, 1⟩ := by
    simpa [h0] using read_single_byte_high (bytes := s) (offset := 0) (by omega) (by rw [h0]; decide)
  have hr1 : readCoreRawInstruction s 1 = .ok ⟨0x20, s.extract 2 34, 34⟩ := by
    simpa [h1] using read_direct_push_at (bytes := s) (offset := 1) (n := 32)
      (by omega) (by rw [h1]; rfl) (by omega) (by omega)
  change getSigOpCountLoop accurate s (s.size + 1) 0 0xff 0 = 0
  rw [hsz]
  simp only [getSigOpCountLoop, hsz, show ¬ 0 ≥ 34 by omega, show ¬ 1 ≥ 34 by omega,
    show 34 ≥ 34 by omega, ↓reduceIte, hr0, hr1, sigOpContribution]
  rfl

/-- Witness Discount Theorem (P2PKH vs P2WPKH vs Taproot):
- Legacy P2PKH output incurs sigop cost `4` (`witnessScaleFactor * 1`),
- Native P2WPKH output incurs creation cost `0` and spend sigop cost `1`,
- Native Taproot v1 output incurs creation cost `0` and spend sigop cost `0`. -/
theorem witness_discount_p2wpkh_vs_p2pkh
    (keyHash xOnlyKey : ByteArray) (witness : List ByteArray)
    (flags : CoreVerificationFlags)
    (hkey : keyHash.size = 20) (htr : xOnlyKey.size = 32)
    (hwit : flags.witness = true) :
    witnessScaleFactor * getSigOpCount false (ScriptBytes.p2pkh keyHash) = 4 ∧
    (witnessScaleFactor * getSigOpCount false (ScriptBytes.p2wpkh keyHash) +
      countWitnessSigOps ByteArray.empty (ScriptBytes.p2wpkh keyHash) witness flags = 1) ∧
    (witnessScaleFactor * getSigOpCount false (p2tr xOnlyKey) +
      countWitnessSigOps ByteArray.empty (p2tr xOnlyKey) witness flags = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessScaleFactor, getSigOpCount_p2pkh false keyHash hkey]
  · simp [getSigOpCount_p2wpkh false keyHash hkey,
      countWitnessSigOps_native_p2wpkh ByteArray.empty keyHash witness flags hwit hkey]
  · simp [getSigOpCount_p2tr false xOnlyKey htr,
      countWitnessSigOps_native_taproot_zero ByteArray.empty xOnlyKey witness flags htr]

/-- Witness Discount Theorem (4x ratio for P2WSH vs P2SH): for any non-witness
script `s` of length `≤ 75`, spending it via P2SH costs `4 * getSigOpCount true s`,
whereas spending it via native P2WSH costs `getSigOpCount true s`. -/
theorem witness_discount_p2wsh_vs_p2sh
    (p2shSpk scriptHash s : ByteArray) (args : List ByteArray)
    (flags : CoreVerificationFlags)
    (hp2shFlag : flags.p2sh = true) (hwitFlag : flags.witness = true)
    (hisp2sh : coreScriptIsP2SH p2shSpk = true)
    (hsh : scriptHash.size = 32)
    (hsLen : s.size ≤ 75)
    (hnotWit : decodeCoreWitnessProgram? s = none) :
    let p2shSig := (⟨#[UInt8.ofNat s.size]⟩ : ByteArray) ++ s
    let p2shInputCost :=
      (if flags.p2sh then witnessScaleFactor * getInputP2SHSigOpCount p2shSig p2shSpk else 0) +
      countWitnessSigOps p2shSig p2shSpk [] flags
    let p2wshInputCost :=
      countWitnessSigOps ByteArray.empty (⟨#[0x00, 0x20]⟩ ++ scriptHash) (args ++ [s]) flags
    p2shInputCost = witnessScaleFactor * p2wshInputCost := by
  dsimp only
  have hpush := lastPushOfPushOnly_directPush s hsLen
  have hnowit := decodeCoreWitnessProgram_of_p2sh_none hisp2sh
  have hp2wsh := countWitnessSigOps_native_p2wsh ByteArray.empty scriptHash s args flags hwitFlag hsh
  rw [hp2wsh]
  simp [hp2shFlag, hwitFlag, hisp2sh, getInputP2SHSigOpCount, getP2SHSigOpCount,
    countWitnessSigOps, hpush, hnowit, hnotWit]

/-! ### Prevout Completeness, Checked Entry Points, Block Additivity & Limit Preservation -/

theorem txPrevoutsComplete_eq_true_iff (tx : Transaction) (prevouts : Array TxOutput) :
    txPrevoutsComplete tx prevouts = true ↔
      isCoinBase tx = true ∨ prevouts.size = tx.inputs.size := by
  simp [txPrevoutsComplete]

theorem blockPrevoutsComplete_eq_true_iff (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput) :
    blockPrevoutsComplete txs prevoutsFor = true ↔
      ∀ tx ∈ txs, txPrevoutsComplete tx (prevoutsFor tx) = true := by
  simp [blockPrevoutsComplete]

/-- Checked transaction sigop cost succeeds with `some cost` iff prevouts are
complete for `tx` and `cost` equals `getTransactionSigOpCost`. -/
theorem getTransactionSigOpCost?_eq_some_iff (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags) (cost : Nat) :
    getTransactionSigOpCost? tx prevouts witnesses flags = some cost ↔
      txPrevoutsComplete tx prevouts = true ∧
      cost = getTransactionSigOpCost tx prevouts witnesses flags := by
  unfold getTransactionSigOpCost?
  cases txPrevoutsComplete tx prevouts <;> simp [eq_comm]

/-- A non-coinbase transaction with mismatched prevout count is rejected (`none`)
by `getTransactionSigOpCost?`. -/
theorem getTransactionSigOpCost?_none_of_missing_prevouts (tx : Transaction)
    (prevouts : Array TxOutput) (witnesses : Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hncb : isCoinBase tx = false) (hne : prevouts.size ≠ tx.inputs.size) :
    getTransactionSigOpCost? tx prevouts witnesses flags = none := by
  simp [getTransactionSigOpCost?, txPrevoutsComplete, hncb, hne]

theorem getTransactionSigOpCost?_none_iff (tx : Transaction) (prevouts : Array TxOutput)
    (witnesses : Array (List ByteArray)) (flags : CoreVerificationFlags) :
    getTransactionSigOpCost? tx prevouts witnesses flags = none ↔
      isCoinBase tx = false ∧ prevouts.size ≠ tx.inputs.size := by
  unfold getTransactionSigOpCost? txPrevoutsComplete
  cases isCoinBase tx <;> by_cases h : prevouts.size = tx.inputs.size <;> simp [h]

theorem getBlockSigOpCost_nil
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) :
    getBlockSigOpCost [] prevoutsFor witnessesFor flags = 0 := rfl

theorem getBlockSigOpCost_cons (tx : Transaction) (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) :
    getBlockSigOpCost (tx :: txs) prevoutsFor witnessesFor flags =
      getTransactionSigOpCost tx (prevoutsFor tx) (witnessesFor tx) flags +
      getBlockSigOpCost txs prevoutsFor witnessesFor flags := rfl

/-- Checked block sigop cost succeeds with `some cost` iff every transaction in
`txs` has complete prevouts and `cost` equals `getBlockSigOpCost`. -/
theorem getBlockSigOpCost?_eq_some_iff (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) (cost : Nat) :
    getBlockSigOpCost? txs prevoutsFor witnessesFor flags = some cost ↔
      blockPrevoutsComplete txs prevoutsFor = true ∧
      cost = getBlockSigOpCost txs prevoutsFor witnessesFor flags := by
  induction txs generalizing cost with
  | nil =>
    simp [getBlockSigOpCost?, blockPrevoutsComplete, getBlockSigOpCost, eq_comm]
  | cons tx rest ih =>
    unfold getBlockSigOpCost?
    rw [getBlockSigOpCost_cons]
    have hcompCons :
        blockPrevoutsComplete (tx :: rest) prevoutsFor =
          (txPrevoutsComplete tx (prevoutsFor tx) && blockPrevoutsComplete rest prevoutsFor) := rfl
    rw [hcompCons]
    cases htx : txPrevoutsComplete tx (prevoutsFor tx) with
    | false =>
      have hnone : getTransactionSigOpCost? tx (prevoutsFor tx) (witnessesFor tx) flags = none := by
        simp [getTransactionSigOpCost?, htx]
      simp [hnone]
    | true =>
      have hsome :
          getTransactionSigOpCost? tx (prevoutsFor tx) (witnessesFor tx) flags =
            some (getTransactionSigOpCost tx (prevoutsFor tx) (witnessesFor tx) flags) := by
        simp [getTransactionSigOpCost?, htx]
      rw [hsome]
      cases hrest : getBlockSigOpCost? rest prevoutsFor witnessesFor flags with
      | none =>
        simp only [Bool.true_and, reduceCtorEq, false_iff, not_and]
        intro hrestComp
        have hsomeRest :=
          (ih (getBlockSigOpCost rest prevoutsFor witnessesFor flags)).mpr ⟨hrestComp, rfl⟩
        rw [hrest] at hsomeRest
        cases hsomeRest
      | some restCost =>
        obtain ⟨hrestComp, hrestEq⟩ := (ih restCost).mp hrest
        simp [hrestComp, hrestEq, eq_comm]

/-- If any transaction in `txs` is non-coinbase with missing/mismatched prevouts,
`getBlockSigOpCost?` returns `none`. -/
theorem getBlockSigOpCost?_none_of_mem_missing_prevouts {tx : Transaction} {txs : List Transaction}
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hmem : tx ∈ txs) (hncb : isCoinBase tx = false)
    (hne : (prevoutsFor tx).size ≠ tx.inputs.size) :
    getBlockSigOpCost? txs prevoutsFor witnessesFor flags = none := by
  cases h : getBlockSigOpCost? txs prevoutsFor witnessesFor flags with
  | none => rfl
  | some cost =>
    obtain ⟨hcomp, _⟩ := (getBlockSigOpCost?_eq_some_iff txs prevoutsFor witnessesFor flags cost).mp h
    have htx := (blockPrevoutsComplete_eq_true_iff txs prevoutsFor).mp hcomp tx hmem
    simp [txPrevoutsComplete, hncb, hne] at htx

/-- Exact characterization of `blockSigOpCostOk`: every non-coinbase transaction
has complete prevouts and the total block sigop cost is at most `80_000`. -/
theorem blockSigOpCostOk_iff (txs : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) :
    blockSigOpCostOk txs prevoutsFor witnessesFor flags ↔
      blockPrevoutsComplete txs prevoutsFor = true ∧
      getBlockSigOpCost txs prevoutsFor witnessesFor flags ≤ maxBlockSigOpsCost := by
  constructor
  · rintro ⟨cost, hcost, hle⟩
    obtain ⟨hcomp, rfl⟩ :=
      (getBlockSigOpCost?_eq_some_iff txs prevoutsFor witnessesFor flags cost).mp hcost
    exact ⟨hcomp, hle⟩
  · rintro ⟨hcomp, hle⟩
    exact ⟨getBlockSigOpCost txs prevoutsFor witnessesFor flags,
      (getBlockSigOpCost?_eq_some_iff txs prevoutsFor witnessesFor flags _).mpr ⟨hcomp, rfl⟩,
      hle⟩

/-- Any block containing a non-coinbase transaction with missing/mismatched
prevouts fails `blockSigOpCostOk`. -/
theorem not_blockSigOpCostOk_of_missing_prevouts {tx : Transaction} {txs : List Transaction}
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hmem : tx ∈ txs) (hncb : isCoinBase tx = false)
    (hne : (prevoutsFor tx).size ≠ tx.inputs.size) :
    ¬ blockSigOpCostOk txs prevoutsFor witnessesFor flags := by
  rintro ⟨cost, hcost, _⟩
  rw [getBlockSigOpCost?_none_of_mem_missing_prevouts prevoutsFor witnessesFor flags hmem hncb hne] at hcost
  cases hcost

/-- Block sigop cost is additive over block concatenation. -/
theorem getBlockSigOpCost_append (txs₁ txs₂ : List Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags) :
    getBlockSigOpCost (txs₁ ++ txs₂) prevoutsFor witnessesFor flags =
      getBlockSigOpCost txs₁ prevoutsFor witnessesFor flags +
      getBlockSigOpCost txs₂ prevoutsFor witnessesFor flags := by
  simp [getBlockSigOpCost, List.map_append, List.sum_append]

/-- Every transaction's sigop cost is bounded by its containing block's sigop cost. -/
theorem getTransactionSigOpCost_le_block_of_mem {tx : Transaction} {txs : List Transaction}
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hmem : tx ∈ txs) :
    getTransactionSigOpCost tx (prevoutsFor tx) (witnessesFor tx) flags ≤
      getBlockSigOpCost txs prevoutsFor witnessesFor flags := by
  induction txs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [getBlockSigOpCost_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      exact Nat.le_add_right _ _
    | inr htl =>
      exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)

/-- Every transaction in a valid block satisfies `txSigOpCost ≤ 80_000`. -/
theorem blockSigOpCostOk_mem_le {tx : Transaction} {txs : List Transaction}
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hok : blockSigOpCostOk txs prevoutsFor witnessesFor flags)
    (hmem : tx ∈ txs) :
    getTransactionSigOpCost tx (prevoutsFor tx) (witnessesFor tx) flags ≤ maxBlockSigOpsCost := by
  obtain ⟨_, hle⟩ := (blockSigOpCostOk_iff txs prevoutsFor witnessesFor flags).mp hok
  exact Nat.le_trans (getTransactionSigOpCost_le_block_of_mem prevoutsFor witnessesFor flags hmem) hle

/-- Sublist monotonicity: any sublist of transactions has no greater sigop cost. -/
theorem getBlockSigOpCost_sublist {txs' txs : List Transaction}
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hsub : List.Sublist txs' txs) :
    getBlockSigOpCost txs' prevoutsFor witnessesFor flags ≤
      getBlockSigOpCost txs prevoutsFor witnessesFor flags := by
  induction hsub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    rw [getBlockSigOpCost_cons]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    rw [getBlockSigOpCost_cons, getBlockSigOpCost_cons]
    exact Nat.add_le_add_left ih _

/-- Any sublist of a valid block preserves `blockSigOpCostOk`. -/
theorem blockSigOpCostOk_sublist {txs' txs : List Transaction}
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hsub : List.Sublist txs' txs)
    (hok : blockSigOpCostOk txs prevoutsFor witnessesFor flags) :
    blockSigOpCostOk txs' prevoutsFor witnessesFor flags := by
  obtain ⟨hcomp, hle⟩ := (blockSigOpCostOk_iff txs prevoutsFor witnessesFor flags).mp hok
  rw [blockSigOpCostOk_iff]
  refine ⟨?_, Nat.le_trans (getBlockSigOpCost_sublist prevoutsFor witnessesFor flags hsub) hle⟩
  rw [blockPrevoutsComplete_eq_true_iff] at hcomp ⊢
  intro tx hmem
  exact hcomp tx (hsub.subset hmem)

/-- Removing any transaction by index from a valid block preserves `blockSigOpCostOk`. -/
theorem blockSigOpCostOk_eraseIdx (txs : List Transaction) (i : Nat)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hok : blockSigOpCostOk txs prevoutsFor witnessesFor flags) :
    blockSigOpCostOk (txs.eraseIdx i) prevoutsFor witnessesFor flags :=
  blockSigOpCostOk_sublist prevoutsFor witnessesFor flags (List.eraseIdx_sublist txs i) hok

/-- Removing any transaction from a split `txs₁ ++ tx :: txs₂` preserves `blockSigOpCostOk`. -/
theorem blockSigOpCostOk_remove_split (txs₁ txs₂ : List Transaction) (tx : Transaction)
    (prevoutsFor : Transaction → Array TxOutput)
    (witnessesFor : Transaction → Array (List ByteArray))
    (flags : CoreVerificationFlags)
    (hok : blockSigOpCostOk (txs₁ ++ tx :: txs₂) prevoutsFor witnessesFor flags) :
    blockSigOpCostOk (txs₁ ++ txs₂) prevoutsFor witnessesFor flags :=
  blockSigOpCostOk_sublist prevoutsFor witnessesFor flags
    (List.Sublist.append_left (List.Sublist.cons tx (List.Sublist.refl txs₂)) txs₁) hok

/-! ## Section 6: Concrete Machine-Checked Test Vectors -/

namespace TestVectors

private def allFlags : CoreVerificationFlags := {
  p2sh := true
  witness := true
  taproot := true
}

private def dummyTxid : ByteArray := ⟨Array.replicate 32 0x01⟩
private def dummyKeyHash : ByteArray := ⟨Array.replicate 20 0x11⟩
private def dummyScriptHash20 : ByteArray := ⟨Array.replicate 20 0x22⟩
private def dummyScriptHash32 : ByteArray := ⟨Array.replicate 32 0x33⟩
private def dummyXOnlyKey : ByteArray := ⟨Array.replicate 32 0x44⟩

private def dummyOutPoint (idx : UInt32 := 0) : OutPoint :=
  { txid := dummyTxid, index := idx }

private def dummyP2SH (hash20 : ByteArray := dummyScriptHash20) : ByteArray :=
  ⟨#[0xa9, 0x14]⟩ ++ hash20 ++ ⟨#[0x87]⟩

private def dummyP2WSH (hash32 : ByteArray := dummyScriptHash32) : ByteArray :=
  ⟨#[0x00, 0x20]⟩ ++ hash32

/-- 2-of-3 bare multisig script using compact 1-byte dummy keys for fast kernel
reduction: `OP_2 <0x01> <0x02> <0x03> OP_3 OP_CHECKMULTISIG`. -/
private def multisig2of3 : ByteArray :=
  ⟨#[0x52, 0x01, 0x01, 0x01, 0x02, 0x01, 0x03, 0x53, 0xae]⟩

private def directPush (b : ByteArray) : ByteArray :=
  ⟨#[UInt8.ofNat b.size]⟩ ++ b

/-- Accurate vs inaccurate counting on a 2-of-3 multisig script (`3` vs `20`). -/
theorem vector_multisig2of3_accurate :
    getSigOpCount true multisig2of3 = 3 := by decide

theorem vector_multisig2of3_inaccurate :
    getSigOpCount false multisig2of3 = 20 := by decide

/-- Truncated push (`0x05` followed by only 2 bytes of `OP_CHECKSIG`) stops
scanning immediately and yields `0` sigops. -/
theorem vector_truncated_push_zero :
    getSigOpCount false ⟨#[0x05, 0xac, 0xac]⟩ = 0 := by decide

/-- Non-push-only `scriptSig` (`OP_CHECKSIG` followed by a push) yields `0` P2SH sigops. -/
theorem vector_non_pushOnly_p2sh_zero :
    getP2SHSigOpCount (⟨#[0xac]⟩ ++ directPush multisig2of3) = 0 := by decide

/-- Vector 1: Legacy P2PKH output transaction → sigop cost `4`. -/
private def txLegacyP2PKH : Transaction := {
  version := 2
  inputs := #[{ previousOutput := dummyOutPoint 0, scriptSig := ByteArray.empty, sequence := 0xffffffff }]
  outputs := #[{ amount := 1000, scriptPubKey := ScriptBytes.p2pkh dummyKeyHash }]
  locktime := 0
}

private def prevoutsEmpty : Array TxOutput :=
  #[{ amount := 2000, scriptPubKey := ByteArray.empty }]

theorem vector_legacy_p2pkh_cost :
    getTransactionSigOpCost txLegacyP2PKH prevoutsEmpty #[[]] allFlags = 4 := by
  have hcb : isCoinBase txLegacyP2PKH = false := by decide
  rw [getTransactionSigOpCost_nonCoinbase _ _ _ _ hcb]
  have hleg : getLegacySigOpCount txLegacyP2PKH = 1 := by
    simp [getLegacySigOpCount, txLegacyP2PKH, getSigOpCount_empty,
      getSigOpCount_p2pkh false dummyKeyHash (by decide)]
  have hp2sh : getP2SHSigOpCountTx txLegacyP2PKH prevoutsEmpty = 0 := by decide
  have hwit : getWitnessSigOpCountTx txLegacyP2PKH prevoutsEmpty #[[]] allFlags = 0 := by decide
  rw [hleg, hp2sh, hwit]
  decide

/-- Vector 2: P2SH 2-of-3 multisig spend → sigop cost `4 * 3 = 12`. -/
private def txP2SHMultisig : Transaction := {
  version := 2
  inputs := #[{
    previousOutput := dummyOutPoint 1
    scriptSig := ⟨#[0x00]⟩ ++ directPush multisig2of3
    sequence := 0xffffffff
  }]
  outputs := #[{ amount := 1000, scriptPubKey := ByteArray.empty }]
  locktime := 0
}

private def prevoutsP2SH : Array TxOutput :=
  #[{ amount := 2000, scriptPubKey := dummyP2SH }]

private theorem dummyP2SH_isP2SH : coreScriptIsP2SH dummyP2SH = true := by decide

private theorem multisig2of3_not_witness : decodeCoreWitnessProgram? multisig2of3 = none := by decide

private theorem p2shMultisig_scriptSig_legacy :
    getSigOpCount false (⟨#[0x00]⟩ ++ directPush multisig2of3) = 0 := by decide

private theorem byteArray_extract_op0_push (b : UInt8) (bs : ByteArray) :
    ((⟨#[0x00]⟩ : ByteArray) ++ ((⟨#[b]⟩ : ByteArray) ++ bs)).extract 2 (2 + bs.size) = bs := by
  ext i hi hi₂
  · simp only [ByteArray.size_data, ByteArray.size_extract, ByteArray.size_append]
    change min (2 + bs.size) (1 + (1 + bs.size)) - 2 = bs.size
    omega
  · rw [← ByteArray.getElem_eq_getElem_data, ← ByteArray.getElem_eq_getElem_data,
      ByteArray.getElem_extract]
    have hlt : 2 + i < ((⟨#[0x00]⟩ : ByteArray) ++ ((⟨#[b]⟩ : ByteArray) ++ bs)).size := by
      simp only [ByteArray.size_append]
      change 2 + i < 1 + (1 + bs.data.size)
      omega
    rw [byteArray_getElem_append_right ⟨#[0x00]⟩ ((⟨#[b]⟩ : ByteArray) ++ bs)
      (by change 1 ≤ 2 + i; omega) hlt]
    have hlt2 : 2 + i - (⟨#[0x00]⟩ : ByteArray).size < ((⟨#[b]⟩ : ByteArray) ++ bs).size := by
      simp only [ByteArray.size_append]
      change 2 + i - 1 < 1 + bs.data.size
      omega
    rw [byteArray_getElem_append_right ⟨#[b]⟩ bs (by change 1 ≤ 2 + i - 1; omega) hlt2]
    congr 1
    change 2 + i - 1 - 1 = i
    omega

private theorem p2shMultisig_scriptSig_lastPush :
    lastPushOfPushOnly? (⟨#[0x00]⟩ ++ directPush multisig2of3) = some multisig2of3 := by
  let b : ByteArray := ⟨#[0x00]⟩ ++ directPush multisig2of3
  have hbsize : b.size = 11 := by decide
  have hb0 : b[0]! = 0x00 := by decide
  have hb1 : b[1]! = 0x09 := by decide
  have hr0 : readCoreRawInstruction b 0 = .ok ⟨0x00, b.extract 1 1, 1⟩ := by
    simpa [hb0] using read_direct_push_at (bytes := b) (offset := 0) (n := 0)
      (by omega) (by rw [hb0]; rfl) (by omega) (by omega)
  have hr1 : readCoreRawInstruction b 1 = .ok ⟨0x09, multisig2of3, 11⟩ := by
    have h1 := read_direct_push_at (bytes := b) (offset := 1) (n := 9)
      (by omega) (by rw [hb1]; rfl) (by omega) (by omega)
    have hex : b.extract 2 11 = multisig2of3 := by
      simpa [b, directPush, show multisig2of3.size = 9 by rfl] using
        byteArray_extract_op0_push (UInt8.ofNat multisig2of3.size) multisig2of3
    simpa [hb1, hex] using h1
  change lastPushLoop b (b.size + 1) 0 ByteArray.empty = some multisig2of3
  rw [hbsize]
  simp only [lastPushLoop, hbsize, show ¬ 0 ≥ 11 by omega, show ¬ 1 ≥ 11 by omega,
    show 11 ≥ 11 by omega, ↓reduceIte, hr0, hr1]
  rfl

theorem vector_p2sh_multisig_2of3_cost :
    getTransactionSigOpCost txP2SHMultisig prevoutsP2SH #[[]] allFlags = 12 := by
  have hcb : isCoinBase txP2SHMultisig = false := by decide
  rw [getTransactionSigOpCost_nonCoinbase _ _ _ _ hcb]
  have hleg : getLegacySigOpCount txP2SHMultisig = 0 := by
    simp [getLegacySigOpCount, txP2SHMultisig, p2shMultisig_scriptSig_legacy, getSigOpCount_empty]
  have hp2sh : getP2SHSigOpCountTx txP2SHMultisig prevoutsP2SH = 3 := by
    rw [getP2SHSigOpCountTx, hcb]
    simp [txP2SHMultisig, prevoutsP2SH, getInputP2SHSigOpCount,
      dummyP2SH_isP2SH, getP2SHSigOpCount, p2shMultisig_scriptSig_lastPush,
      vector_multisig2of3_accurate]
  have hwit : getWitnessSigOpCountTx txP2SHMultisig prevoutsP2SH #[[]] allFlags = 0 := by
    rw [getWitnessSigOpCountTx, hcb]
    simp [txP2SHMultisig, prevoutsP2SH, countWitnessSigOps,
      allFlags, dummyP2SH_isP2SH, decodeCoreWitnessProgram_of_p2sh_none dummyP2SH_isP2SH,
      p2shMultisig_scriptSig_lastPush, multisig2of3_not_witness]
  rw [hleg, hp2sh, hwit]
  decide

/-- Vector 3: Native P2WPKH spend → sigop cost `1`. -/
private def txNativeP2WPKH : Transaction := {
  version := 2
  inputs := #[{ previousOutput := dummyOutPoint 2, scriptSig := ByteArray.empty, sequence := 0xffffffff }]
  outputs := #[{ amount := 1000, scriptPubKey := ByteArray.empty }]
  locktime := 0
}

private def prevoutsP2WPKH : Array TxOutput :=
  #[{ amount := 2000, scriptPubKey := ScriptBytes.p2wpkh dummyKeyHash }]

theorem vector_native_p2wpkh_cost :
    getTransactionSigOpCost txNativeP2WPKH prevoutsP2WPKH
      #[[⟨#[0x30]⟩, ⟨#[0x02]⟩]] allFlags = 1 := by decide

/-- Vector 4: P2SH-P2WPKH spend → sigop cost `1` (`0` P2SH + `1` witness). -/
private def txP2SHP2WPKH : Transaction := {
  version := 2
  inputs := #[{
    previousOutput := dummyOutPoint 3
    scriptSig := directPush (ScriptBytes.p2wpkh dummyKeyHash)
    sequence := 0xffffffff
  }]
  outputs := #[{ amount := 1000, scriptPubKey := ByteArray.empty }]
  locktime := 0
}

theorem vector_p2sh_p2wpkh_cost :
    getTransactionSigOpCost txP2SHP2WPKH prevoutsP2SH
      #[[⟨#[0x30]⟩, ⟨#[0x02]⟩]] allFlags = 1 := by decide

/-- Vector 5: Native P2WSH 2-of-3 multisig spend → sigop cost `3`. -/
private def txNativeP2WSH : Transaction := {
  version := 2
  inputs := #[{ previousOutput := dummyOutPoint 4, scriptSig := ByteArray.empty, sequence := 0xffffffff }]
  outputs := #[{ amount := 1000, scriptPubKey := ByteArray.empty }]
  locktime := 0
}

private def prevoutsP2WSH : Array TxOutput :=
  #[{ amount := 2000, scriptPubKey := dummyP2WSH }]

theorem vector_native_p2wsh_2of3_cost :
    getTransactionSigOpCost txNativeP2WSH prevoutsP2WSH
      #[[ByteArray.empty, ⟨#[0x30]⟩, ⟨#[0x31]⟩, multisig2of3]] allFlags = 3 := by decide

/-- Vector 6: Native Taproot (witness v1) spend → sigop cost `0`. -/
private def txNativeTaproot : Transaction := {
  version := 2
  inputs := #[{ previousOutput := dummyOutPoint 5, scriptSig := ByteArray.empty, sequence := 0xffffffff }]
  outputs := #[{ amount := 1000, scriptPubKey := p2tr dummyXOnlyKey }]
  locktime := 0
}

private def prevoutsTaproot : Array TxOutput :=
  #[{ amount := 2000, scriptPubKey := p2tr dummyXOnlyKey }]

theorem vector_native_taproot_cost :
    getTransactionSigOpCost txNativeTaproot prevoutsTaproot
      #[[⟨Array.replicate 64 0xaa⟩]] allFlags = 0 := by decide

/-- Vector 7: Coinbase transaction ignores prevouts and witnesses, charging only
`4 * legacy` (here `4` for one P2PKH output). -/
private def txCoinbase : Transaction := {
  version := 2
  inputs := #[{
    previousOutput := { txid := nullTxid, index := 0xffffffff }
    scriptSig := ⟨#[0x03, 0x01, 0x00, 0x00]⟩
    sequence := 0xffffffff
  }]
  outputs := #[{ amount := 312500000, scriptPubKey := ScriptBytes.p2pkh dummyKeyHash }]
  locktime := 0
}

theorem vector_coinbase_cost :
    getTransactionSigOpCost txCoinbase prevoutsP2SH #[[multisig2of3]] allFlags = 4 := by
  have hcb : isCoinBase txCoinbase = true := by decide
  rw [getTransactionSigOpCost_coinbase _ _ _ _ hcb]
  have hleg : getLegacySigOpCount txCoinbase = 1 := by
    have hin : getSigOpCount false ⟨#[0x03, 0x01, 0x00, 0x00]⟩ = 0 := by decide
    simp [getLegacySigOpCount, txCoinbase, hin,
      getSigOpCount_p2pkh false dummyKeyHash (by decide)]
  rw [hleg]
  rfl

/-- Vector 8: Block combining coinbase and all six spend/output vectors has
total sigop cost `4 + 4 + 12 + 1 + 1 + 3 + 0 = 25 ≤ 80_000`. -/
private def sampleBlock : List Transaction :=
  [txCoinbase, txLegacyP2PKH, txP2SHMultisig, txNativeP2WPKH, txP2SHP2WPKH, txNativeP2WSH, txNativeTaproot]

private def samplePrevouts (tx : Transaction) : Array TxOutput :=
  if tx.inputs[0]?.map (·.previousOutput.index) == some 0 then prevoutsEmpty
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 1 then prevoutsP2SH
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 2 then prevoutsP2WPKH
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 3 then prevoutsP2SH
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 4 then prevoutsP2WSH
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 5 then prevoutsTaproot
  else prevoutsP2SH

private def sampleWitnesses (tx : Transaction) : Array (List ByteArray) :=
  if tx.inputs[0]?.map (·.previousOutput.index) == some 2 then #[[⟨#[0x30]⟩, ⟨#[0x02]⟩]]
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 3 then #[[⟨#[0x30]⟩, ⟨#[0x02]⟩]]
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 4 then
    #[[ByteArray.empty, ⟨#[0x30]⟩, ⟨#[0x31]⟩, multisig2of3]]
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 5 then #[[⟨Array.replicate 64 0xaa⟩]]
  else if tx.inputs[0]?.map (·.previousOutput.index) == some 0xffffffff then #[[multisig2of3]]
  else #[[]]

theorem vector_sample_block_cost :
    getBlockSigOpCost sampleBlock samplePrevouts sampleWitnesses allFlags = 25 := by
  simp only [sampleBlock, getBlockSigOpCost_cons, getBlockSigOpCost_nil]
  have hp0 : samplePrevouts txCoinbase = prevoutsP2SH := rfl
  have hw0 : sampleWitnesses txCoinbase = #[[multisig2of3]] := rfl
  have hp1 : samplePrevouts txLegacyP2PKH = prevoutsEmpty := rfl
  have hw1 : sampleWitnesses txLegacyP2PKH = #[[]] := rfl
  have hp2 : samplePrevouts txP2SHMultisig = prevoutsP2SH := rfl
  have hw2 : sampleWitnesses txP2SHMultisig = #[[]] := rfl
  have hp3 : samplePrevouts txNativeP2WPKH = prevoutsP2WPKH := rfl
  have hw3 : sampleWitnesses txNativeP2WPKH = #[[⟨#[0x30]⟩, ⟨#[0x02]⟩]] := rfl
  have hp4 : samplePrevouts txP2SHP2WPKH = prevoutsP2SH := rfl
  have hw4 : sampleWitnesses txP2SHP2WPKH = #[[⟨#[0x30]⟩, ⟨#[0x02]⟩]] := rfl
  have hp5 : samplePrevouts txNativeP2WSH = prevoutsP2WSH := rfl
  have hw5 : sampleWitnesses txNativeP2WSH = #[[ByteArray.empty, ⟨#[0x30]⟩, ⟨#[0x31]⟩, multisig2of3]] := rfl
  have hp6 : samplePrevouts txNativeTaproot = prevoutsTaproot := rfl
  have hw6 : sampleWitnesses txNativeTaproot = #[[⟨Array.replicate 64 0xaa⟩]] := rfl
  rw [hp0, hw0, hp1, hw1, hp2, hw2, hp3, hw3, hp4, hw4, hp5, hw5, hp6, hw6,
    vector_coinbase_cost, vector_legacy_p2pkh_cost, vector_p2sh_multisig_2of3_cost,
    vector_native_p2wpkh_cost, vector_p2sh_p2wpkh_cost, vector_native_p2wsh_2of3_cost,
    vector_native_taproot_cost]

theorem vector_coinbase_empty_prevouts_cost? :
    getTransactionSigOpCost? txCoinbase #[] #[] allFlags = some 4 := by
  rw [getTransactionSigOpCost?_eq_some_iff]
  refine ⟨by decide, ?_⟩
  have hcb : isCoinBase txCoinbase = true := by decide
  rw [getTransactionSigOpCost_coinbase _ _ _ _ hcb]
  have hleg : getLegacySigOpCount txCoinbase = 1 := by
    have hin : getSigOpCount false ⟨#[0x03, 0x01, 0x00, 0x00]⟩ = 0 := by decide
    simp [getLegacySigOpCount, txCoinbase, hin,
      getSigOpCount_p2pkh false dummyKeyHash (by decide)]
  rw [hleg]
  rfl

theorem vector_sample_block_cost_checked :
    getBlockSigOpCost? sampleBlock samplePrevouts sampleWitnesses allFlags = some 25 := by
  rw [getBlockSigOpCost?_eq_some_iff]
  exact ⟨by decide, vector_sample_block_cost.symm⟩

theorem vector_sample_block_ok :
    blockSigOpCostOk sampleBlock samplePrevouts sampleWitnesses allFlags := by
  rw [blockSigOpCostOk_iff]
  refine ⟨by decide, ?_⟩
  rw [vector_sample_block_cost]
  decide

end TestVectors

/-- Concrete kernel-checked regression test for missing prevouts on a
non-coinbase P2SH transaction: passing `prevouts := #[]` fails
`getTransactionSigOpCost?` with `none`, fails `getBlockSigOpCost?` with `none`,
and is rejected by `blockSigOpCostOk`. -/
theorem blockSigOpCostOk_false_of_missing_prevouts :
    getTransactionSigOpCost? TestVectors.txP2SHMultisig #[] #[[]] TestVectors.allFlags = none ∧
    getBlockSigOpCost? [TestVectors.txP2SHMultisig] (fun _ => #[]) (fun _ => #[[]]) TestVectors.allFlags = none ∧
    ¬ blockSigOpCostOk [TestVectors.txP2SHMultisig] (fun _ => #[]) (fun _ => #[[]]) TestVectors.allFlags := by
  have hncb : isCoinBase TestVectors.txP2SHMultisig = false := by decide
  have hne : (#[] : Array TxOutput).size ≠ TestVectors.txP2SHMultisig.inputs.size := by decide
  have htx : getTransactionSigOpCost? TestVectors.txP2SHMultisig #[] #[[]] TestVectors.allFlags = none :=
    getTransactionSigOpCost?_none_of_missing_prevouts _ _ _ _ hncb hne
  have hblk : getBlockSigOpCost? [TestVectors.txP2SHMultisig] (fun _ => #[]) (fun _ => #[[]]) TestVectors.allFlags = none := by
    simp [getBlockSigOpCost?, htx]
  refine ⟨htx, hblk, ?_⟩
  exact not_blockSigOpCostOk_of_missing_prevouts (fun _ => #[]) (fun _ => #[[]]) TestVectors.allFlags
    (List.mem_cons_self ..) hncb hne

end LeanMiniscript.Bitcoin.SigOpCost
