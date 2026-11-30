import LeanMiniscript.Bitcoin.Secp256k1CurveProofs
import LeanMiniscript.Bitcoin.EcdsaProofs

namespace LeanMiniscript.Bitcoin.Secp256k1.Jacobian
open Affine

/-- A finite point represents (X/Z²,Y/Z³). All Z = 0 triples represent infinity. -/
structure Point where
  x : F
  y : F
  z : F

def infinity : Point := ⟨0,1,0⟩

def Represents (j : Point) : Coordinates → Prop
  | none => j.z = 0
  | some (x,y) => j.z ≠ 0 ∧ j.x = x*j.z^2 ∧ j.y = y*j.z^3

def double (p : Point) : Point :=
  let s := 4*p.x*p.y^2
  let m := 3*p.x^2
  let x := m^2-2*s
  ⟨x, m*(s-x)-8*p.y^4, 2*p.y*p.z⟩

def addMixed (p : Point) (u v : F) : Point :=
  if p.z = 0 then ⟨u,v,1⟩ else
  let h := u*p.z^2-p.x
  let r := v*p.z^3-p.y
  if h = 0 then
    if r = 0 then double p else infinity
  else
    let x := r^2-h^3-2*p.x*h^2
    ⟨x, r*(p.x*h^2-x)-p.y*h^3, p.z*h⟩

private theorem prod_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun eq => (mul_eq_zero eq).elim ha hb

private theorem pow_ne (a : F) (ha : a ≠ 0) (k : Nat) : a^k ≠ 0 := by
  induction k with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; decide
  | succ k ih => rw [Lean.Grind.Semiring.pow_succ]; exact prod_ne ih ha

theorem double_represents {p : Point} {q : Coordinates} (h : Represents p q) :
    Represents (double p) (add q q) := by
  rcases q with _ | ⟨x,y⟩
  · change p.z = 0 at h
    change 2*p.y*p.z = 0
    rw [h]; grind
  obtain ⟨hz, hx, hy⟩ := h
  by_cases vertical : y+y = 0
  · simp only [add, vertical, and_self, if_true, Represents, double]
    grobner
  · have den : 2*y ≠ 0 := fun eq => vertical (by grind)
    have yn : y ≠ 0 := by rintro rfl; apply vertical; decide
    have nz := prod_ne (prod_ne (by decide : (2:F) ≠ 0) (prod_ne yn (pow_ne _ hz 3))) hz
    have inv := inverse _ den
    simp only [add, vertical, and_false, if_false, if_true, third, Represents, double]
    generalize (2*y)^(field-2) = i at *
    rw [hx, hy]
    exact ⟨nz, by grobner, by grobner⟩

theorem addMixed_represents {p : Point} {q : Coordinates} {u v : F}
    (h : Represents p q) (onQ : OnCurve q) (onU : onCurve u v) :
    Represents (addMixed p u v) (add q (some (u,v))) := by
  rcases q with _ | ⟨x,y⟩
  · change p.z = 0 at h
    simp only [addMixed, h, if_true, add, Represents]
    exact ⟨by decide, by grind, by grind⟩
  obtain ⟨hz, hx, hy⟩ := h
  change onCurve x y at onQ
  simp only [addMixed, hz, if_false, hx, hy]
  have xfactor : u*p.z^2-x*p.z^2 = (u-x)*p.z^2 := by grind
  have yfactor : v*p.z^3-y*p.z^3 = (v-y)*p.z^3 := by grind
  by_cases same : x = u
  · subst u
    simp only [show x*p.z^2-x*p.z^2 = 0 by grind, if_true]
    by_cases equalY : y = v
    · subst v
      simpa only [show y*p.z^3-y*p.z^3 = 0 by grind, if_true] using
        double_represents (q := some (x,y)) ⟨hz,hx,hy⟩
    · have vertical := (square_roots (onQ.trans onU.symm)).resolve_left equalY
      have diff : v-y ≠ 0 := fun eq => equalY (by grind)
      rw [yfactor, if_neg (prod_ne diff (pow_ne _ hz 3))]
      simp only [add, vertical, and_self, if_true, Represents, infinity]
  · have diff : u-x ≠ 0 := fun eq => same (by grind)
    have hne := prod_ne diff (pow_ne _ hz 2)
    have inv := inverse _ diff
    simp only [xfactor, hne, if_false, add, same, false_and, third, Represents]
    generalize (u-x)^(field-2) = i at *
    exact ⟨prod_ne hz hne, by grobner, by grobner⟩

/-- Double-and-add using Jacobian doublings and mixed affine additions. -/
def multiple (x y : F) (k : Nat) : Point :=
  if k = 0 then infinity else
    let d := double (multiple x y (k/2))
    if k%2 = 0 then d else addMixed d x y
termination_by k
decreasing_by omega

theorem multiple_represents {x y : F} (curve : onCurve x y) {k q}
    (chain : Multiple (some (x,y)) k q) : Represents (multiple x y k) q := by
  induction chain with
  | zero => rw [multiple]; rfl
  | @even k q nz _ ih =>
    rw [multiple]
    simpa only [show 2*k ≠ 0 by omega, if_false, show 2*k/2 = k by omega,
      show 2*k%2 = 0 by omega, if_true] using double_represents ih
  | @odd k q chain ih =>
    rw [multiple]
    simp only [show 2*k+1 ≠ 0 by omega, if_false, show (2*k+1)/2 = k by omega,
      show (2*k+1)%2 ≠ 0 by omega]
    have onQ := multiple_onCurve (p := some (x,y)) curve chain
    exact addMixed_represents (double_represents ih) (add_onCurve onQ onQ) curve

private theorem cancel {a b d : F} (hd : d ≠ 0) (eq : a*d = b*d) : a = b := by
  have zero : (a-b)*d = 0 := by grobner
  have := (mul_eq_zero zero).resolve_right hd
  grind

theorem represents_unique {j : Point} {p q : Coordinates}
    (hp : Represents j p) (hq : Represents j q) : p = q := by
  rcases p with _ | ⟨x,y⟩ <;> rcases q with _ | ⟨u,v⟩
  · rfl
  · exact False.elim (hq.1 hp)
  · exact False.elim (hp.1 hq)
  · have ex := cancel (pow_ne _ hp.1 2) (hp.2.1.symm.trans hq.2.1)
    have ey := cancel (pow_ne _ hp.1 3) (hp.2.2.symm.trans hq.2.2)
    rw [ex,ey]

theorem multiple_iff {x y : F} (curve : onCurve x y) (k : Nat) (q : Coordinates) :
    Multiple (some (x,y)) k q ↔ Represents (multiple x y k) q := by
  refine ⟨multiple_represents curve, fun rep => ?_⟩
  obtain ⟨p,chain,_⟩ := (pointMul_eq_iff (some (x,y)) k _).mp rfl
  exact represents_unique (multiple_represents curve chain) rep ▸ chain

set_option maxRecDepth 8192 in
private theorem generator_z :
    (multiple (residue generator.get!.1) (residue generator.get!.2) order).z = 0 := by
  decide +kernel

/-- The generator's n-fold binary multiple reaches infinity in the
executable affine implementation. -/
theorem generator_multiple_order : pointMul generator order = none := by
  have g : encode basePoint = generator := by decide
  obtain ⟨q,chain,eq⟩ := (pointMul_eq_iff basePoint order _).mp rfl
  have rep := multiple_represents generator_onCurve chain
  cases q with
  | none => rw [← g, ← eq]; rfl
  | some q =>
    exact False.elim (rep.1 generator_z)

end LeanMiniscript.Bitcoin.Secp256k1.Jacobian

namespace LeanMiniscript.Bitcoin
open Secp256k1 Secp256k1.Affine Secp256k1.Jacobian

theorem Bip340.schnorr_jacobian_iff (sig key msg : ByteArray) :
    Schnorr.verify sig key msg = true ↔
    let r := Bip340.integer (sig.extract 0 32)
    let s := Bip340.integer (sig.extract 32 64)
    Bip340.ParsesSignature sig r s ∧ ∃ p a b y, Bip340.ParsesKey key p ∧
      Represents (multiple (residue generator.get!.1) (residue generator.get!.2) s) a ∧
      Represents (multiple (residue p.1) (residue p.2) (order-Bip340.challenge sig key msg)) b ∧
      encode (add a b) = some (r,y) ∧ y % 2 = 0 := by
  rw [schnorr_iff]
  dsimp only
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,a,b,y,pk,hp,ha,hb,sum,even⟩
    exact ⟨p,a,b,y,pk,multiple_represents generator_onCurve ha,multiple_represents hp hb,sum,even⟩
  · rintro ⟨p,a,b,y,pk,ha,hb,sum,even⟩
    have hp := parsedKey_onCurve pk
    exact ⟨p,a,b,y,pk,hp,(multiple_iff generator_onCurve ..).mpr ha,
      (multiple_iff hp ..).mpr hb,sum,even⟩

theorem EcdsaSpec.parsedKey_onCurve {key p} (h : EcdsaSpec.ParsesKey key p) :
    onCurve (residue p.1) (residue p.2) := by
  rcases h with ⟨_,q,lift,rfl⟩ | ⟨_,_,_,square,_,rfl⟩
  · have curve := Affine.parsedKey_onCurve lift
    have bound := (Bip340.parsedKey_coordinates lift).2.2.1
    dsimp only
    split
    · exact curve
    · have neg : residue (field-q.2) = -residue q.2 := by
        apply Fin.ext; simp [residue, Fin.ofNat, Fin.neg_def, Nat.mod_eq_of_lt bound]
      rw [neg]; unfold onCurve at *; grind
  · unfold onCurve
    rw [← residue_pow, ← residue_pow]
    apply Fin.ext
    simpa only [residue, Fin.ofNat, Fin.val_add, show (7 : F).val = 7 from rfl,
      Nat.mod_add_mod] using square

theorem EcdsaSpec.equation_jacobian_iff {key p} (pk : EcdsaSpec.ParsesKey key p) (r s z : Nat) :
    EcdsaSpec.Equation p r s z ↔
    let inv := s^(order-2) % order
    ∃ a b, Represents (multiple (residue generator.get!.1) (residue generator.get!.2)
      (z*inv % order)) a ∧
      Represents (multiple (residue p.1) (residue p.2) (r*inv % order)) b ∧
      ∃ x y, add a b = some (x,y) ∧ x.val % order = r := by
  simp only [EcdsaSpec.Equation, basePoint, multiple_iff generator_onCurve,
    multiple_iff (EcdsaSpec.parsedKey_onCurve pk)]

end LeanMiniscript.Bitcoin
