import LeanMiniscript.Bitcoin.StrictDerScalarProofs

namespace LeanMiniscript.Bitcoin.LaxDer

/-- Positions in a long-form length before its significant digits. The
prefix consists of zeroes; the next digit is nonzero or the field is empty. -/
def ZeroPrefix (b : ByteArray) (start width k : Nat) : Prop :=
  k ≤ width ∧ (∀ j, j < k → b[start+j]! = 0) ∧ (k = width ∨ b[start+k]! ≠ 0)

private def zeros (b : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if b[start]! = 0 then 1 + zeros b (start+1) n else 0

private theorem zeros_iff (b : ByteArray) (start width k : Nat) :
    ZeroPrefix b start width k ↔ k = zeros b start width := by
  induction width generalizing start k with
  | zero => cases k <;> simp [ZeroPrefix, zeros]
  | succ n ih =>
    cases k with
    | zero => by_cases h : b[start]! = 0 <;> simp [ZeroPrefix, zeros, h, Nat.add_comm 1]
    | succ k =>
      have step : ZeroPrefix b start (n+1) (k+1) ↔
          b[start]! = 0 ∧ ZeroPrefix b (start+1) n k := by
        unfold ZeroPrefix
        constructor
        · rintro ⟨bound, allZeros, last⟩
          refine ⟨by simpa using allZeros 0 (by omega), by omega, ?_, ?_⟩
          · intro j hj
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using allZeros (j+1) (by omega)
          · simpa [Nat.add_assoc, Nat.add_comm 1 k] using last
        · rintro ⟨first, bound, allZeros, last⟩
          refine ⟨by omega, ?_, ?_⟩
          · intro j hj; cases j with
            | zero => simpa using first
            | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using allZeros j (by omega)
          · simpa [Nat.add_assoc, Nat.add_comm 1 k] using last
      rw [step, ih, zeros]
      split <;> simp_all [Nat.add_comm 1]

private def scanStep (b : ByteArray) (_ : Nat) (s : Nat × Nat) : Id (ForInStep (Nat × Nat)) :=
  if b[s.2]! == 0 then .yield (s.1-1,s.2+1) else .done s

private theorem scan (b : ByteArray) (indices : List Nat) (pos : Nat) :
    forIn indices (indices.length,pos) (scanStep b) =
      (indices.length - zeros b pos indices.length, pos + zeros b pos indices.length) := by
  induction indices generalizing pos with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons, List.forIn_cons, scanStep, zeros]
    by_cases z : b[pos]! = 0
    · simp only [z, beq_self_eq_true, if_true, Nat.add_sub_cancel, bind,
        ih]
      congr 1 <;> omega
    · simp [z, bind, pure]

/-- Both length forms consume exactly the prefix declared by their leading
octet. At most three significant long-form digits are accepted. -/
inductive Length (b : ByteArray) (i : Nat) : Nat → Nat → Prop where
  | short (hi : i < b.size) (h : b[i]!.toNat < 128) : Length b i b[i]!.toNat (i+1)
  | long (hi : i < b.size) (h : 128 ≤ b[i]!.toNat)
      (width : Nat) (hw : width = b[i]!.toNat-128) (fit : i+1+width ≤ b.size)
      (k : Nat) (zeroes : ZeroPrefix b (i+1) width k) (small : width-k < 4) :
      Length b i (Bip340.integer (b.extract (i+1+k) (i+1+width))) (i+1+width)

private theorem reader (b : ByteArray) (i : Nat) :
    ECDSA.readLength b i =
    if i ≥ b.size then none else
    let first := b[i]!.toNat
    if first < 128 then some (first,i+1) else
    let w := first-128
    let k := zeros b (i+1) w
    if w > b.size-(i+1) ∨ w-k ≥ 4 then none else
      some (Bip340.integer (b.extract (i+1+k) (i+1+w)), i+1+w) := by
  unfold ECDSA.readLength
  split <;> try dsimp only
  · rfl
  split <;> try dsimp only
  · rfl
  split
  · rename_i bad; simp [bad]
  · rename_i fit
    let w := b[i]!.toNat-128
    have scanEq := scan b (List.range' 0 w 1) (i+1)
    simp only [List.length_range'] at scanEq
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.div_one, Nat.add_one_sub_one]
    change (Id.run (do
      let s ← forIn (List.range' 0 w 1) (w,i+1) (scanStep b)
      if s.1 ≥ 4 then pure none else pure (some
        (Secp256k1.decodeBE (b.extract s.2 (s.2+s.1)), s.2+s.1)))) = _
    rw [scanEq]
    have bound := ((zeros_iff b (i+1) w _).mpr rfl).1
    simp only [Id.run, bind, pure]
    change (if w - zeros b (i+1) w ≥ 4 then _ else _) = _
    rw [show i+1+zeros b (i+1) w+(w-zeros b (i+1) w) = i+1+w by omega,
      Bip340.decodeBE_eq]
    simp only [fit, false_or, w]

theorem length_iff (b : ByteArray) (i n next : Nat) :
    ECDSA.readLength b i = some (n,next) ↔ Length b i n next := by
  constructor
  · rw [reader]
    intro parsed
    split at parsed
    · contradiction
    · rename_i hi
      dsimp only at parsed
      split at parsed
      · cases parsed; exact .short (by omega) (by assumption)
      · rename_i long
        split at parsed
        · contradiction
        · rename_i fit
          simp only [Option.some.injEq, Prod.mk.injEq] at parsed
          rw [← parsed.1, ← parsed.2]
          exact .long (by omega) (by omega) (b[i]!.toNat-128) rfl (by omega)
            (zeros b (i+1) (b[i]!.toNat-128))
            ((zeros_iff ..).mpr rfl) (by omega)
  · intro parsed; cases parsed with
    | short hi h => simp [reader, Nat.not_le.mpr hi, h]
    | long hi h w hw fit k pre small =>
      subst w
      rw [(zeros_iff ..).mp pre] at *
      simp only [reader, Nat.not_le.mpr hi, if_false, Nat.not_lt.mpr h]
      rw [if_neg (by omega)]

private theorem length_bound {b i n next} (h : Length b i n next) : next ≤ b.size := by
  cases h <;> omega

/-- One INTEGER tag, its encoded length, and exactly that many payload bytes. -/
def IntegerAt (b : ByteArray) (i : Nat) (payload : ByteArray) (next : Nat) : Prop :=
  i < b.size ∧ b[i]! = 0x02 ∧ ∃ n start, Length b (i+1) n start ∧
    start+n ≤ b.size ∧ next = start+n ∧ payload = b.extract start next

private def readInteger (b : ByteArray) (i : Nat) : Option (ByteArray × Nat) := do
  if i ≥ b.size || b[i]! != 2 then none else
  let (n,start) ← ECDSA.readLength b (i+1)
  if n > b.size - start then none else
    some (b.extract start (start+n),start+n)

private theorem readInteger_iff (b : ByteArray) (i : Nat) (p : ByteArray) (next : Nat) :
    readInteger b i = some (p,next) ↔ IntegerAt b i p next := by
  constructor
  · unfold readInteger
    intro read
    split at read
    · contradiction
    · rename_i tag
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
        Nat.not_le, Decidable.not_not] at tag
      cases len : ECDSA.readLength b (i+1) with
      | none => simp [len, bind, Option.bind] at read
      | some pair =>
        obtain ⟨n,start⟩ := pair
        have h := (length_iff ..).mp len
        have bound := length_bound h
        simp only [len, bind, Option.bind] at read
        split at read
        · contradiction
        · simp only [Option.some.injEq, Prod.mk.injEq] at read
          exact ⟨tag.1, tag.2, n, start, h, by omega, read.2.symm, by rw [← read.1, ← read.2]⟩
  · rintro ⟨hi,tag,n,start,len,fit,rfl,rfl⟩
    simp [readInteger, Nat.not_le.mpr hi, tag, (length_iff ..).mpr len,
      show ¬ n > b.size-start by omega]

/-- Core skips the sequence's length octets; its numeric value does not
bound the two INTEGERs. The bytes after the second payload are unrestricted. -/
def Parses (b : ByteArray) (rs : Nat × Nat) : Prop :=
  2 ≤ b.size ∧ b[0]! = 0x30 ∧ ∃ r mid s finish,
    IntegerAt b (2+(b[1]!.toNat-128)) r mid ∧ IntegerAt b mid s finish ∧
    rs = StrictDer.checked (Bip340.integer r) (Bip340.integer s)

private def parseFields (b : ByteArray) : Option (Nat × Nat) := do
  if b.size < 2 || b[0]! != 0x30 then none else
  let (r,mid) ← readInteger b (2+(b[1]!.toNat-128))
  let (s,_) ← readInteger b mid
  some (StrictDer.checked (Bip340.integer r) (Bip340.integer s))

private theorem parseFields_eq (b : ByteArray) : ECDSA.parseLaxDER b = parseFields b := by
  unfold ECDSA.parseLaxDER parseFields
  split
  · rfl
  · have skip : (if b[1]!.toNat ≥ 128 then b[1]!.toNat - 128 else 0) =
        b[1]!.toNat - 128 := by split <;> omega
    simp only [skip, readInteger]
    split
    · rfl
    · cases hr : ECDSA.readLength b (2+(b[1]!.toNat-128)+1) with
      | none => rfl
      | some pair =>
        obtain ⟨n,start⟩ := pair
        simp only [bind, Option.bind]
        split
        · rfl
        dsimp only
        split
        · rfl
        · cases hs : ECDSA.readLength b (start+n+1) with
          | none => rfl
          | some pair =>
            obtain ⟨m,pos⟩ := pair
            simp only
            split
            · rfl
            · exact StrictDer.converted _ _

theorem parse_iff (b : ByteArray) (rs : Nat × Nat) :
    ECDSA.parseLaxDER b = some rs ↔ Parses b rs := by
  rw [parseFields_eq]
  unfold parseFields Parses
  split
  · rename_i bad
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at bad
    rcases bad with size | tag
    · simp [Nat.not_le.mpr size]
    · simp [tag]
  · rename_i good
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or,
      Nat.not_lt, Decidable.not_not] at good
    simp only [good.1, good.2, true_and, bind, Option.bind_eq_some_iff,
      Option.some.injEq]
    constructor
    · rintro ⟨⟨r,mid⟩,hr,⟨s,last⟩,hs,eq⟩
      exact ⟨r,mid,s,last,(readInteger_iff ..).mp hr,(readInteger_iff ..).mp hs,eq.symm⟩
    · rintro ⟨r,mid,s,last,hr,hs,eq⟩
      exact ⟨(r,mid),(readInteger_iff ..).mpr hr,(s,last),(readInteger_iff ..).mpr hs,eq.symm⟩

theorem reject_iff (b : ByteArray) :
    ECDSA.parseLaxDER b = none ↔ ¬ ∃ rs, Parses b rs := by
  simp only [← parse_iff]
  cases ECDSA.parseLaxDER b <;> simp

theorem strict_subset {sig : ByteArray} (h : Script.DerPolicy.Strict sig) :
    Parses (sig.extract 0 (sig.size-1))
      (StrictDer.checked (StrictDer.scalars sig).1 (StrictDer.scalars sig).2) :=
  (parse_iff ..).mp (StrictDer.parseLaxDER_eq h)

theorem verify_iff (sig key digest : ByteArray) :
    ECDSA.verify sig key digest = true ↔ digest.size = 32 ∧ ∃ rs, Parses sig rs ∧
    ∃ p, EcdsaSpec.ParsesKey key p ∧ rs.1 ≠ 0 ∧ rs.2 ≠ 0 ∧
      EcdsaSpec.Equation p rs.1 rs.2 (Bip340.integer digest) := by
  simp only [EcdsaSpec.verify_iff, EcdsaSpec.Accepts, parse_iff]

end LeanMiniscript.Bitcoin.LaxDer
