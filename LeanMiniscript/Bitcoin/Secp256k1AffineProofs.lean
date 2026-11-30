import LeanMiniscript.Bitcoin.Bip340Proofs

namespace LeanMiniscript.Bitcoin.Secp256k1

/-- Binary modular exponentiation agrees with mathematical exponentiation,
including exponent zero and Lean's total remainder at modulus zero. -/
theorem powMod_eq (a e m : Nat) : powMod a e m = a ^ e % m := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [powMod]
    split
    · rename_i zero; simp [zero]
    · rename_i nz
      rw [ih (e / 2) (by omega)]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add]
      split
      · rename_i even; rw [show e / 2 + e / 2 = e by omega]
      · rename_i odd; rw [← Nat.pow_succ, show (e / 2 + e / 2).succ = e by omega]

namespace Affine

instance : NeZero field := ⟨by decide⟩
abbrev F := Fin field
abbrev Coordinates := Option (F × F)

def residue (x : Nat) : F := Fin.ofNat field x
def encode (p : Coordinates) : Point := p.map fun (x, y) => (x.val, y.val)
def onCurve (x y : F) : Prop := y ^ 2 = x ^ 3 + 7

/-- Third intersection and reflection in affine coordinates over ℤ/pℤ. -/
def third (x y u slope : F) : F × F :=
  let x' := slope * slope - x - u
  (x', slope * (x - x') - y)

/-- Substituting the line through (x,y) into the cubic leaves this divided
difference at u. Its vanishing also covers a tangent with u = x. -/
theorem third_onCurve {x y u m : F} (h : onCurve x y)
    (line : m^2*(u-x) + 2*y*m = u^2+u*x+x^2) :
    onCurve (third x y u m).1 (third x y u m).2 := by
  unfold onCurve at *
  simp only [third]
  grind

theorem tangent_onCurve {x y m : F} (h : onCurve x y) (tangent : 2*y*m = 3*x^2) :
    onCurve (third x y x m).1 (third x y x m).2 := by
  apply third_onCurve h
  grind

def add : Coordinates → Coordinates → Coordinates
  | none, q => q
  | p, none => p
  | some (x, y), some (u, v) =>
    if x = u ∧ y + v = 0 then none
    else
      let slope := if x = u then 3 * x * x * (2 * y) ^ (field - 2)
        else (v - y) * (u - x) ^ (field - 2)
      some (third x y u slope)

/-- The ordinary secant or tangent sum stays on the cubic as soon as the
chosen power inverts the nonzero slope denominator. -/
theorem sum_onCurve {x y u v : F} (p : onCurve x y) (q : onCurve u v)
    (inverse : let d := if x = u then 2*y else u-x; d * d ^ (field - 2) = 1)
    {r : F × F} (sum : add (some (x,y)) (some (u,v)) = some r) : onCurve r.1 r.2 := by
  simp only [add] at sum
  split at sum
  · simp at sum
  · split at sum
    · rename_i same
      subst u
      simp at inverse
      cases Option.some.inj sum
      apply tangent_onCurve p
      generalize (2*y)^(field-2) = i at *
      grobner
    · rename_i distinct
      simp only [if_neg distinct] at inverse
      cases Option.some.inj sum
      apply third_onCurve p
      unfold onCurve at p q
      generalize (u-x)^(field-2) = i at *
      grobner

private theorem residue_mul (a b : Nat) : residue (a * b) = residue a * residue b := by
  apply Fin.ext; simp [residue, Fin.mul_def, Fin.ofNat]

private theorem residue_pow (a e : Nat) : residue (a ^ e) = residue a ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Nat.pow_succ, residue_mul, ih]; rfl

private theorem sub_value (a b : F) : (a - b).val =
    (a.val + field - b.val) % field := by
  change (field - b.val + a.val) % field = _
  congr 1; have := b.isLt; omega

private theorem residue_val (x : F) : residue x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem residue_mod (a : Nat) : residue (a % field) = residue a := Fin.ext (Nat.mod_mod ..)

private theorem sub_eq (a b : Nat) : sub a b = (residue a - residue b).val := by
  rw [sub_value]; rfl

/-- Refinement of the executable affine branches, for every pair of
canonical coordinates and infinity, with the specified Fermat exponent. -/
theorem pointAdd_encode (p q : Coordinates) :
    pointAdd (encode p) (encode q) = encode (add p q) := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨x,y⟩
    cases q with
    | none => rfl
    | some q =>
      rcases q with ⟨u,v⟩
      have vertical : (y + v = 0) ↔ (y.val + v.val) % field = 0 := Fin.ext_iff
      simp only [encode, Option.map_some, pointAdd, add, Bool.and_eq_true, decide_eq_true_eq,
        Fin.ext_iff (a := x) (b := u), vertical]
      split
      · rfl
      · simp only [third, Option.map_some, powMod_eq]
        split <;> simp only [sub_eq, residue_val, residue_mod, residue_mul, residue_pow,
          show residue 3 = 3 from rfl, show residue 2 = 2 from rfl]

def neg (p : Coordinates) : Coordinates := p.map fun (x,y) => (x,-y)

theorem add_neg (p : Coordinates) : add p (neg p) = none := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨x,y⟩
    have h : y + -y = 0 := by grind
    simp [add, neg, h]

theorem generator_onCurve : onCurve (residue generator.get!.1) (residue generator.get!.2) := by
  unfold onCurve
  decide

/-- A successful x-only lift lies on the curve even after parity reflection. -/
theorem parsedKey_onCurve {key : ByteArray} {p : Nat × Nat} (h : Bip340.ParsesKey key p) :
    onCurve (residue p.1) (residue p.2) := by
  obtain ⟨_, xBound, root, pt⟩ := h
  generalize hx : Bip340.integer key = x at *
  generalize hy : powMod ((x ^ 3 + 7) % field) ((field + 1) / 4) field = y at *
  have yBound : y < field := by rw [← hy, powMod_eq]; exact Nat.mod_lt _ (by decide)
  have curve : residue y ^ 2 = residue x ^ 3 + 7 := by
    rw [← residue_pow, ← residue_pow]
    apply Fin.ext
    change y ^ 2 % field = (x ^ 3 % field + 7) % field
    simpa only [Nat.mod_add_mod] using root
  rw [pt]
  split
  · exact curve
  · have reflect : residue (field - y) = -residue y := by
      apply Fin.ext
      simp [residue, Fin.ofNat, Fin.neg_def, Nat.mod_eq_of_lt yBound]
    unfold onCurve
    dsimp only
    rw [reflect]
    grind

/-- Natural scalar multiplication by a binary addition chain. Each
constructor records the actual sum or double in the residue ring. -/
inductive Multiple (p : Coordinates) : Nat → Coordinates → Prop where
  | zero : Multiple p 0 none
  | even {k q} (nonzero : k ≠ 0) (half : Multiple p k q) : Multiple p (2*k) (add q q)
  | odd {k q} (half : Multiple p k q) : Multiple p (2*k+1) (add (add q q) p)

private theorem mul_exists (p : Coordinates) (n : Nat) :
    ∃ q, Multiple p n q ∧ pointMul (encode p) n = encode q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [pointMul]
    split
    · rename_i zero; subst n; exact ⟨none, .zero, rfl⟩
    · rename_i nz
      obtain ⟨q, hq, eq⟩ := ih (n / 2) (by omega)
      simp only [eq, pointAdd_encode]
      split
      · rename_i even
        exact ⟨_, (show 2*(n/2) = n by omega) ▸ Multiple.even (by omega) hq, rfl⟩
      · rename_i odd
        exact ⟨_, (show 2*(n/2)+1 = n by omega) ▸ Multiple.odd hq, rfl⟩

theorem pointMul_of_multiple {p q n} (h : Multiple p n q) : pointMul (encode p) n = encode q := by
  induction h with
  | zero => rw [pointMul]; rfl
  | @even k q nz _ ih =>
    rw [pointMul]
    simp [Nat.mul_comm 2, show k * 2 ≠ 0 by omega, ih, pointAdd_encode]
  | odd _ ih =>
    rw [pointMul]
    simp [Nat.mul_comm 2, Nat.add_div, ih, pointAdd_encode]

theorem pointMul_eq_iff (p : Coordinates) (n : Nat) (r : Point) :
    pointMul (encode p) n = r ↔ ∃ q, Multiple p n q ∧ encode q = r := by
  obtain ⟨q,h,eq⟩ := mul_exists p n
  exact ⟨fun hr => ⟨q,h,eq.symm.trans hr⟩, fun ⟨_,hq,hr⟩ => (pointMul_of_multiple hq).trans hr⟩

def basePoint : Coordinates := some (residue generator.get!.1, residue generator.get!.2)

/-- The BIP340 equation uses the binary multiples of the generator and
the parsed on-curve key and their affine sum in the coordinate ring. -/
theorem schnorr_iff (sig key msg : ByteArray) :
    Schnorr.verify sig key msg = true ↔
    let r := Bip340.integer (sig.extract 0 32)
    let s := Bip340.integer (sig.extract 32 64)
    Bip340.ParsesSignature sig r s ∧ ∃ p a b y, Bip340.ParsesKey key p ∧
      onCurve (residue p.1) (residue p.2) ∧ Multiple basePoint s a ∧
      Multiple (some (residue p.1, residue p.2)) (order - Bip340.challenge sig key msg) b ∧
      encode (add a b) = some (r,y) ∧ y % 2 = 0 := by
  rw [Bip340.verify_iff]
  unfold Bip340.Accepts
  dsimp only
  have gen : encode basePoint = generator := by decide
  have keyEq (p : Nat × Nat) (h : Bip340.ParsesKey key p) :
      encode (some (residue p.1, residue p.2)) = some p := by
    have b := Bip340.parsedKey_coordinates h
    simp [encode, residue, Fin.ofNat, Nat.mod_eq_of_lt b.2.1, Nat.mod_eq_of_lt b.2.2.1]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,h,y,sum,even⟩
    obtain ⟨a,ha,ea⟩ := mul_exists basePoint (Bip340.integer (sig.extract 32 64))
    obtain ⟨b,hb,eb⟩ := mul_exists (some (residue p.1,residue p.2)) (order - Bip340.challenge sig key msg)
    rw [← gen, ← keyEq p h, ea, eb, pointAdd_encode] at sum
    exact ⟨p,a,b,y,h,parsedKey_onCurve h,ha,hb,sum,even⟩
  · rintro ⟨p,a,b,y,h,_,ha,hb,sum,even⟩
    refine ⟨p,h,y,?_,even⟩
    rw [← gen, ← keyEq p h, pointMul_of_multiple ha, pointMul_of_multiple hb, pointAdd_encode, sum]

end Affine
end LeanMiniscript.Bitcoin.Secp256k1
