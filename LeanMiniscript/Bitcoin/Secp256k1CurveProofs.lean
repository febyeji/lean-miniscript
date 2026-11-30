import LeanMiniscript.Bitcoin.Secp256k1PrimeProofs

namespace LeanMiniscript.Bitcoin.Secp256k1.Affine

theorem fermat (a : F) (ha : a ≠ 0) : a ^ (field-1) = 1 := by
  rw [← residue_val a, ← residue_pow]
  apply Fin.ext
  apply field_fermat _ _ a.isLt
  exact Nat.pos_of_ne_zero fun hz => ha (Fin.ext hz)

theorem inverse (a : F) (ha : a ≠ 0) : a * a ^ (field-2) = 1 := by
  have exp : field-1 = (field-2)+1 := by decide
  have h := fermat a ha
  rw [exp, Lean.Grind.Semiring.pow_succ] at h
  grind

theorem mul_eq_zero {a b : F} (zero : a*b = 0) : a = 0 ∨ b = 0 := by
  by_cases h : a = 0
  · exact .inl h
  · have unit := inverse a h
    generalize a^(field-2) = i at unit
    right
    grobner

theorem square_roots {a b : F} (sq : a^2 = b^2) : a = b ∨ a+b = 0 := by
  have zero : (a-b)*(a+b) = 0 := by grind
  rcases mul_eq_zero zero with diff | sum
  · exact Or.inl (by grind)
  · exact Or.inr sum

/-- At infinity the curve condition is vacuous. -/
def OnCurve : Coordinates → Prop
  | none => True
  | some (x,y) => onCurve x y

theorem add_onCurve {p q : Coordinates} (hp : OnCurve p) (hq : OnCurve q) :
    OnCurve (add p q) := by
  rcases p with _ | ⟨x,y⟩
  · exact hq
  rcases q with _ | ⟨u,v⟩
  · exact hp
  change onCurve x y at hp
  change onCurve u v at hq
  cases sum : add (some (x,y)) (some (u,v)) with
  | none => trivial
  | some r =>
    apply sum_onCurve hp hq _ sum
    apply inverse
    split
    · rename_i same
      subst u
      have roots := square_roots (hp.trans hq.symm)
      have nonvertical : y+v ≠ 0 := by
        intro eq
        simp [add, eq] at sum
      have sameY := roots.resolve_right nonvertical
      subst v
      exact fun eq => nonvertical (by grind)
    · rename_i different
      exact fun eq => different (by grind)

theorem multiple_onCurve {p q : Coordinates} {k : Nat}
    (hp : OnCurve p) (h : Multiple p k q) : OnCurve q := by
  induction h with
  | zero => trivial
  | even _ _ ih => exact add_onCurve ih ih
  | odd _ ih => exact add_onCurve (add_onCurve ih ih) hp

theorem add_comm {p q : Coordinates} (hp : OnCurve p) (hq : OnCurve q) :
    add p q = add q p := by
  rcases p with _ | ⟨x,y⟩ <;> rcases q with _ | ⟨u,v⟩
  · rfl
  · rfl
  · rfl
  change onCurve x y at hp
  change onCurve u v at hq
  by_cases same : x = u
  · subst u
    rcases square_roots (hp.trans hq.symm) with rfl | sum
    · rfl
    · have reverse : v+y = 0 := by grind
      simp [add, sum, reverse]
  · have forward : u-x ≠ 0 := by intro eq; exact same (by grind)
    have backward : x-u ≠ 0 := by intro eq; exact same (by grind)
    have a := inverse _ forward
    have b := inverse _ backward
    simp only [add, same, Ne.symm same, false_and, if_false, Option.some.injEq, third,
      Prod.mk.injEq]
    generalize (u-x)^(field-2) = i at *
    generalize (x-u)^(field-2) = j at *
    have sign : i = -j := by grobner
    rw [sign]
    constructor <;> grobner

/-- At a fixed x, only one canonical even y can lie on the cubic. -/
theorem even_y_unique {x y v : F} (hy : onCurve x y) (hv : onCurve x v)
    (ey : y.val % 2 = 0) (ev : v.val % 2 = 0) : y = v := by
  rcases square_roots (hy.trans hv.symm) with same | sum
  · exact same
  · have eq : (y.val + v.val) % field = 0 := congrArg Fin.val sum
    have yBound := y.isLt
    have vBound := v.isLt
    have odd : field % 2 = 1 := by decide
    by_cases h : y.val + v.val < field
    · rw [Nat.mod_eq_of_lt h] at eq
      apply Fin.ext; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
      omega

/-- A finite point cannot be its own negative: −7 is not a cube modulo p. -/
theorem y_ne_zero {x y : F} (point : onCurve x y) : y ≠ 0 := by
  rintro rfl
  have cube : x^3 = -7 := by unfold onCurve at point; grind
  have bound : x.val ≠ 0 := by
    intro zero
    have eq : x = 0 := Fin.ext zero
    rw [eq] at cube
    exact (by decide : (0:F)^3 ≠ -7) cube
  have eq : x.val^3 % field = field-7 := by
    rw [← residue_val x, ← residue_pow] at cube
    exact congrArg Fin.val cube
  let e := (field-1)/3
  have witness : powMod (field-7) e field ≠ 1 := by decide +kernel
  apply witness
  calc
    powMod (field-7) e field = (x.val^3 % field)^e % field := by rw [powMod_eq, eq]
    _ = (x.val^3)^e % field := (Nat.pow_mod ..).symm
    _ = x.val^(3*e) % field := by rw [Nat.pow_mul]
    _ = 1 := by rw [show 3*e = field-1 by decide]; exact field_fermat _ (by omega) x.isLt

private theorem root_candidate {m e : Nat} (y : Nat) (exp : 2*(e*2) = (m-1)+2)
    (fermatY : y ≠ 0 → y^(m-1) % m = 1) :
    (powMod (y^2 % m) e m)^2 % m = y^2 % m := by
  rw [powMod_eq, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_mod, ← Nat.pow_mul,
    exp, Nat.pow_add, Nat.mul_mod]
  by_cases h : y = 0
  · simp [h]
  · rw [fermatY h, Nat.one_mul, Nat.mod_mod]

/-- BIP340 key parsing is equivalent to existence of the specified canonical
even point, including completeness of the p ≡ 3 (mod 4) square-root step. -/
theorem parsesKey_iff_even_point (key : ByteArray) (x y : Nat) :
    Bip340.ParsesKey key (x,y) ↔ key.size = 32 ∧ x = Bip340.integer key ∧
      x < field ∧ y < field ∧ y % 2 = 0 ∧ onCurve (residue x) (residue y) := by
  constructor
  · intro h
    obtain ⟨hx, bx, by', even⟩ := Bip340.parsedKey_coordinates h
    exact ⟨h.1, hx, bx, by', even, parsedKey_onCurve h⟩
  · rintro ⟨size, rfl, bx, by', even, point⟩
    let x := Bip340.integer key
    let c := (x^3+7) % field
    let root := powMod c ((field+1)/4) field
    have square : y^2 % field = c := by
      unfold onCurve at point
      rw [← residue_pow, ← residue_pow] at point
      have eq := congrArg Fin.val point
      change y^2 % field = ((x^3%field)+7)%field at eq
      simpa [c, Nat.mod_add_mod] using eq
    have candidate : root^2 % field = c := by
      dsimp only [root]
      rw [← square]
      exact root_candidate y (by decide) (fun nz => field_fermat y (by omega) by')
    let v := if root % 2 = 0 then root else field-root
    have parsed : Bip340.ParsesKey key (x,v) := ⟨size, bx, candidate, rfl⟩
    obtain ⟨_, _, bv, ev⟩ := Bip340.parsedKey_coordinates parsed
    have ry : (residue y).val = y := Nat.mod_eq_of_lt by'
    have rv : (residue v).val = v := Nat.mod_eq_of_lt bv
    have pv : onCurve (residue x) (residue v) := parsedKey_onCurve parsed
    have same : residue y = residue v := even_y_unique point pv (by rw [ry]; exact even)
      (by rw [rv]; exact ev)
    have eq : y = v := ry.symm.trans ((congrArg Fin.val same).trans rv)
    exact eq.symm ▸ parsed

end LeanMiniscript.Bitcoin.Secp256k1.Affine
