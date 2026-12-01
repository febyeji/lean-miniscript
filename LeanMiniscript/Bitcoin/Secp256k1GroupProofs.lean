import LeanMiniscript.Bitcoin.Secp256k1JacobianProofs
import LeanMiniscript.Bitcoin.Secp256k1MathlibProofs
import LeanMiniscript.Bitcoin.LaxDerProofs
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace LeanMiniscript.Bitcoin.Secp256k1.Group
open Affine

instance : Fact (Nat.Prime field) := ⟨field_natPrime⟩

abbrev K := ZMod field
def curve : WeierstrassCurve.Affine K := ⟨0, 0, 0, 0, 7⟩
abbrev CurvePoint := curve.Point

theorem equation_iff (x y : K) : curve.Equation x y ↔ onCurve x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, onCurve]
  rfl

theorem nonsingular_iff (x y : K) : curve.Nonsingular x y ↔ onCurve x y := by
  refine ⟨fun h => (equation_iff ..).mp h.1, fun h => ?_⟩
  apply (curve.nonsingular_iff' x y).mpr
  refine ⟨(equation_iff ..).mpr h, Or.inr ?_⟩
  simpa [curve] using mul_ne_zero (by decide : (2 : K) ≠ 0) (show y ≠ 0 from y_ne_zero h)

def coordinates : CurvePoint → Coordinates
  | .zero => none
  | .some x y _ => some (x,y)

def point : (p : Coordinates) → OnCurve p → CurvePoint
  | none, _ => 0
  | some (x,y), h => .some x y ((nonsingular_iff x y).mpr h)

theorem coordinates_point (p : Coordinates) (h : OnCurve p) : coordinates (point p h) = p := by
  rcases p with _ | ⟨x,y⟩ <;> rfl

theorem coordinates_injective : Function.Injective coordinates := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) eq <;> simp_all [coordinates]

private theorem fermat_inv {d : K} (nz : d ≠ 0) : d^(field-2) = d⁻¹ := by
  have transfer (e : Nat) (h : let a : F := d; a*a^e = 1) : d*d^e = 1 := h
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel₀ nz]
  exact transfer (field-2) (Affine.inverse d nz)

private theorem negY (x y : K) : curve.negY x y = -y := by
  simp [curve, WeierstrassCurve.Affine.negY]

private theorem slope (x y u v : K) (onP : onCurve x y) (nonvertical : ¬(x=u ∧ y+v=0)) :
    curve.slope x u y v = if x=u then 3*x*x*(2*y)^(field-2)
      else (v-y)*(u-x)^(field-2) := by
  rw [WeierstrassCurve.Affine.slope, negY, negY]
  by_cases same : x = u
  · subst u
    have diff : y ≠ -v := fun eq => nonvertical ⟨rfl, eq_neg_iff_add_eq_zero.mp eq⟩
    have den := mul_ne_zero (by decide : (2 : K) ≠ 0) (show y ≠ 0 from y_ne_zero onP)
    simp only [if_true, diff, if_false, curve, zero_mul, mul_zero, add_zero, sub_zero,
      sub_neg_eq_add, ← two_mul, fermat_inv den, div_eq_mul_inv, sq, mul_assoc]
  · simp only [same, if_false, fermat_inv (sub_ne_zero.mpr (Ne.symm same))]
    calc (y-v)/(x-u) = (-(v-y))/(-(u-x)) := by simp only [neg_sub]
      _ = (v-y)*(u-x)⁻¹ := by rw [neg_div_neg_eq, div_eq_mul_inv]

private theorem third_eq (x y u m : K) :
    (curve.addX x u m, curve.addY x u y m) = third x y u m := by
  change (_, _) = (m*m-x-u, m*(x-(m*m-x-u))-y)
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, curve, zero_mul,
    add_zero, sub_zero, sq, Prod.mk.injEq]
  exact ⟨trivial, by ring⟩

private theorem slope_coordinates (x y u v : K) (e : Nat) :
    (if x=u then 3*x*x*(2*y)^e else (v-y)*(u-x)^e) =
    (let a : F := x; let b : F := y; let c : F := u; let d : F := v
     if a=c then 3*a*a*(2*b)^e else (d-b)*(c-a)^e) := rfl

/-- Projection of the Weierstrass group law agrees with every branch of
the executable affine sum on canonical points, including infinity. -/
theorem coordinates_add (p q : CurvePoint) :
    coordinates (p+q) = add (coordinates p) (coordinates q) := by
  cases p with
  | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]; rfl
  | some x y h =>
    cases q with
    | zero => rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]; rfl
    | some u v k =>
      change coordinates (_ + _) = add (some (x,y)) (some (u,v))
      rw [add]
      split
      · rename_i vertical
        have hy : y = curve.negY u v := by
          rw [negY]; exact eq_neg_iff_add_eq_zero.mpr vertical.2
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq (W := curve) vertical.1 hy]
        rfl
      · rename_i ordinary
        have hn : ¬(x=u ∧ y=curve.negY u v) := by
          rwa [negY, eq_neg_iff_add_eq_zero]
        rw [WeierstrassCurve.Affine.Point.add_some hn]
        change some (curve.addX x u _, curve.addY x u y _) = _
        rw [third_eq, slope x y u v ((nonsingular_iff ..).mp h) ordinary]
        exact congrArg (fun m => some (third x y u m)) (slope_coordinates x y u v (field-2))

theorem affine_add_assoc {a b c : Coordinates} (ha : OnCurve a) (hb : OnCurve b) (hc : OnCurve c) :
    add (add a b) c = add a (add b c) := by
  have eq := congrArg coordinates (add_assoc (point a ha) (point b hb) (point c hc))
  simpa only [coordinates_add, coordinates_point] using eq

theorem multiple_iff (p : CurvePoint) (k : Nat) (q : Coordinates) :
    Multiple (coordinates p) k q ↔ q = coordinates (k • p) := by
  have forward {n r} (chain : Multiple (coordinates p) n r) : r = coordinates (n • p) := by
    induction chain with
    | zero => rw [zero_nsmul]; rfl
    | even _ _ ih => rw [ih, ← coordinates_add, two_mul, add_nsmul]
    | odd _ ih => rw [ih, two_mul, add_nsmul, add_nsmul, one_nsmul, coordinates_add, coordinates_add]
  refine ⟨forward, fun eq => ?_⟩
  obtain ⟨r, chain, _⟩ := (pointMul_eq_iff (coordinates p) k _).mp rfl
  exact ((forward chain).trans eq.symm) ▸ chain

def G : CurvePoint := point basePoint generator_onCurve

theorem pointMul_group (p : CurvePoint) (k : Nat) :
    pointMul (encode (coordinates p)) k = encode (coordinates (k • p)) :=
  pointMul_of_multiple ((multiple_iff p k _).mpr rfl)

def bip340Point {key p} (pk : Bip340.ParsesKey key p) : CurvePoint :=
  point (some (residue p.1,residue p.2)) (Affine.parsedKey_onCurve pk)

def ecdsaPoint {key p} (pk : EcdsaSpec.ParsesKey key p) : CurvePoint :=
  point (some (residue p.1,residue p.2)) (EcdsaSpec.parsedKey_onCurve pk)

theorem schnorr_group_iff (sig key msg : ByteArray) : Schnorr.verify sig key msg = true ↔
    let r := Bip340.integer (sig.extract 0 32)
    let s := Bip340.integer (sig.extract 32 64)
    Bip340.ParsesSignature sig r s ∧ ∃ p, ∃ pk : Bip340.ParsesKey key p, ∃ y,
      encode (coordinates (s • G + (order - Bip340.challenge sig key msg) • bip340Point pk)) =
        some (r,y) ∧ y % 2 = 0 := by
  rw [Affine.schnorr_iff]
  dsimp only
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,a,b,y,pk,_,ha,hb,sum,even⟩
    refine ⟨p,pk,y,?_,even⟩
    rw [coordinates_add, ← (multiple_iff G ..).mp ha, ← (multiple_iff (bip340Point pk) ..).mp hb]
    exact sum
  · rintro ⟨p,pk,y,sum,even⟩
    rw [coordinates_add] at sum
    exact ⟨p,_,_,y,pk,Affine.parsedKey_onCurve pk,(multiple_iff G ..).mpr rfl,
      (multiple_iff (bip340Point pk) ..).mpr rfl,sum,even⟩

theorem ecdsa_equation_iff {key p} (pk : EcdsaSpec.ParsesKey key p) (r s z : Nat) :
    EcdsaSpec.Equation p r s z ↔
    let inv := s^(order-2) % order
    ∃ x y, coordinates ((z*inv % order) • G + (r*inv % order) • ecdsaPoint pk) =
      some (x,y) ∧ x.val % order = r := by
  unfold EcdsaSpec.Equation
  dsimp only
  constructor
  · rintro ⟨a,b,ha,hb,x,y,sum,matchX⟩
    refine ⟨x,y,?_,matchX⟩
    rw [coordinates_add, ← (multiple_iff G ..).mp ha, ← (multiple_iff (ecdsaPoint pk) ..).mp hb]
    exact sum
  · rintro ⟨x,y,sum,matchX⟩
    rw [coordinates_add] at sum
    exact ⟨_,_,(multiple_iff G ..).mpr rfl,(multiple_iff (ecdsaPoint pk) ..).mpr rfl,
      x,y,sum,matchX⟩

theorem ecdsa_group_iff (sig key digest : ByteArray) : ECDSA.verify sig key digest = true ↔
    digest.size = 32 ∧ ∃ rs, LaxDer.Parses sig rs ∧ ∃ p, ∃ pk : EcdsaSpec.ParsesKey key p,
      rs.1 ≠ 0 ∧ rs.2 ≠ 0 ∧
      let inv := rs.2^(order-2) % order
      ∃ x y, coordinates ((Bip340.integer digest*inv % order) • G +
        (rs.1*inv % order) • ecdsaPoint pk) = some (x,y) ∧ x.val % order = rs.1 := by
  rw [LaxDer.verify_iff]
  constructor
  · rintro ⟨len,rs,der,p,pk,r,s,eq⟩
    exact ⟨len,rs,der,p,pk,r,s,(ecdsa_equation_iff pk ..).mp eq⟩
  · rintro ⟨len,rs,der,p,pk,r,s,eq⟩
    exact ⟨len,rs,der,p,pk,r,s,(ecdsa_equation_iff pk ..).mpr eq⟩

end LeanMiniscript.Bitcoin.Secp256k1.Group
