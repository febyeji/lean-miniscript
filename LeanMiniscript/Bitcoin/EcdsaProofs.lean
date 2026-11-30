import LeanMiniscript.Bitcoin.ECDSA
import LeanMiniscript.Bitcoin.Secp256k1AffineProofs

namespace LeanMiniscript.Bitcoin.EcdsaSpec
open Secp256k1 Secp256k1.Affine

def Compressed (key : ByteArray) : Prop := key.size = 33 ∧ (key[0]! = 2 ∨ key[0]! = 3)
def Full (key : ByteArray) : Prop := key.size = 65 ∧ (key[0]! = 4 ∨ key[0]! = 6 ∨ key[0]! = 7)

/-- SEC compressed and uncompressed keys, with the parity-consistent
hybrid encodings accepted by the underlying Core checker. -/
def ParsesKey (key : ByteArray) (p : Nat × Nat) : Prop :=
  let xb := key.extract 1 33
  let x := Bip340.integer xb
  let y := Bip340.integer (key.extract 33 65)
  (Compressed key ∧ ∃ q : Nat × Nat, Bip340.ParsesKey xb q ∧
    (q.1, if key[0]! = 2 then q.2 else field - q.2) = p) ∨
  (Full key ∧ x < field ∧ y < field ∧ y^2 % field = (x^3+7) % field ∧
    (key[0]! = 4 ∨ y%2 = key[0]!.toNat%2) ∧ (x,y) = p)

private theorem curveRhs (x : Nat) : (x*x%field*x+7)%field = (x^3+7)%field := by
  rw [← Nat.mod_add_mod ((x*x%field)*x) field 7, Nat.mod_mul_mod, Nat.mod_add_mod]
  simp [Nat.pow_succ]

theorem parsePublicKey_iff (key : ByteArray) (p : Nat × Nat) :
    ECDSA.parsePublicKey key = some p ↔ ParsesKey key p := by
  unfold ECDSA.parsePublicKey ParsesKey
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bip340.parsesKey_iff]
  by_cases c : Compressed key
  · have size := c.1
    have nf : ¬ Full key := fun f => by have := f.1; omega
    have head := c
    unfold Compressed at head
    simp only [head, if_true, c, nf, false_and, or_false, true_and]
    have width : (key.extract 1 33).size = 32 := by simp [size]
    simp only [width, true_and]
    cases liftX (decodeBE (key.extract 1 33)) with
    | none => simp
    | some xy => rcases xy with ⟨x,y⟩; simp
  · simp only [show ¬ (key.size = 33 ∧ (key[0]! = 2 ∨ key[0]! = 3)) from c,
      if_false, c, false_and, false_or]
    by_cases f : Full key
    · have head : key.size = 65 ∧ ((key[0]! = 4 ∨ key[0]! = 6) ∨ key[0]! = 7) := by
        simpa [Full, or_assoc] using f
      simp only [head, if_true, f, true_and, Bip340.decodeBE_eq, curveRhs]
      simp only [← Nat.pow_two, bne_iff_ne, decide_eq_true_eq]
      split <;> simp_all <;> grind
    · have head : ¬ (key.size = 65 ∧ ((key[0]! = 4 ∨ key[0]! = 6) ∨ key[0]! = 7)) := by
        simpa [Full, or_assoc] using f
      simp [head, f]

/-- ECDSA's two scalars, Fermat inverse, and x-coordinate comparison.
Core's permissive DER parser supplies the scalars before Script policy. -/
private def rawAccepts (sig key digest : ByteArray) : Prop :=
  digest.size = 32 ∧ ∃ rs, ECDSA.parseLaxDER sig = some rs ∧ ∃ p, ParsesKey key p ∧
    rs.1 ≠ 0 ∧ rs.2 ≠ 0 ∧
    let inv := rs.2^(order-2) % order
    ∃ q, pointAdd (pointMul generator (Bip340.integer digest * inv % order))
      (pointMul (some p) (rs.1*inv % order)) = some q ∧ q.1 % order = rs.1

private theorem verify_raw (sig key digest : ByteArray) : ECDSA.verify sig key digest = true ↔ rawAccepts sig key digest := by
  simp only [ECDSA.verify, rawAccepts, ← parsePublicKey_iff, powMod_eq, Bip340.decodeBE_eq]
  by_cases d : digest.size = 32
  · cases der : ECDSA.parseLaxDER sig with
    | none => simp [d]
    | some rs =>
      rcases rs with ⟨r,s⟩
      cases pk : ECDSA.parsePublicKey key with
      | none => simp [d]
      | some p =>
        by_cases zero : r = 0 ∨ s = 0
        · rcases zero with h|h <;> simp [d, h]
        · have r0 : r ≠ 0 := fun h => zero (.inl h)
          have s0 : s ≠ 0 := fun h => zero (.inr h)
          cases sum : pointAdd (pointMul generator (Bip340.integer digest * s^(order-2) % order))
            (pointMul (some p) (r*s^(order-2) % order)) with
          | none => simp [d, r0, s0, sum]
          | some xy => rcases xy with ⟨x,y⟩; simp [d, r0, s0, sum]
  · simp [d]

/-- SEC decoding bounds x. Reducing y here also covers a parity reflection
of a zero root without using a curve-order or primality hypothesis. -/
private inductive Rep : Point → Coordinates → Prop where
  | infinity : Rep none none
  | finite (x : F) (y : Nat) : Rep (some (x.val,y)) (some (x,residue y))

private theorem encode_rep (p : Coordinates) : Rep (encode p) p := by
  cases p with
  | none => exact .infinity
  | some q =>
    rcases q with ⟨x,y⟩
    have eq : residue y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
    simpa only [eq, encode, Option.map_some] using Rep.finite x y.val

private theorem rawSum (x u : F) (y v : Nat) :
    pointAdd (some (x.val,y)) (some (u.val,v)) =
      pointAdd (encode (some (x,residue y))) (encode (some (u,residue v))) := by
  have inv : powMod (2*(y%field)) (field-2) field = powMod (2*y) (field-2) field := by
    rw [powMod_eq, powMod_eq, Nat.pow_mod, Nat.mul_mod_mod, ← Nat.pow_mod]
  simp only [encode, Option.map_some, residue, Fin.ofNat, Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt u.isLt, pointAdd, sub, Nat.mod_mod, Nat.add_mod_mod,
    Nat.mod_add_mod, inv]

private theorem rep_add {p q a b} (hp : Rep p a) (hq : Rep q b) :
    Rep (pointAdd p q) (add a b) := by
  cases hp with
  | infinity => exact hq
  | finite x y =>
    cases hq with
    | infinity => exact .finite x y
    | finite u v => rw [rawSum, pointAdd_encode]; apply encode_rep

private theorem rep_mul {p a} (hp : Rep p a) {n q} (h : Multiple a n q) :
    Rep (pointMul p n) q := by
  induction h with
  | zero => rw [pointMul]; exact .infinity
  | @even k q nz _ ih =>
    rw [pointMul]
    simpa only [Nat.mul_comm 2, show k * 2 ≠ 0 by omega,
      if_false, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_mod_left, if_true] using
      rep_add ih ih
  | @odd k q _ ih =>
    rw [pointMul]
    simp [Nat.mul_comm 2, Nat.add_div]
    exact rep_add (rep_add ih ih) hp

private theorem key_rep {key p} (h : ParsesKey key p) :
    Rep (some p) (some (residue p.1, residue p.2)) := by
  have bound : p.1 < field := by
    rcases h with ⟨_,q,parsed,eq⟩ | ⟨_,xb,_,_,_,eq⟩
    · subst p; exact (Bip340.parsedKey_coordinates parsed).2.1
    · subst p; exact xb
  rcases p with ⟨x,y⟩
  simpa only [residue, Fin.ofNat, Nat.mod_eq_of_lt bound] using Rep.finite (residue x) y

private theorem xTest {p a} (h : Rep p a) (r : Nat) :
    (∃ q, p = some q ∧ q.1 % order = r) ↔
    ∃ x y, a = some (x,y) ∧ x.val % order = r := by
  cases h <;> simp

def Equation (p : Nat × Nat) (r s z : Nat) : Prop :=
  let inv := s^(order-2) % order
  ∃ a b, Multiple basePoint (z*inv % order) a ∧
    Multiple (some (residue p.1, residue p.2)) (r*inv % order) b ∧
    ∃ x y, add a b = some (x,y) ∧ x.val % order = r

private theorem equation_iff {key p} (pk : ParsesKey key p) (r s z : Nat) :
    (∃ q, pointAdd (pointMul generator (z*(s^(order-2)%order)%order))
      (pointMul (some p) (r*(s^(order-2)%order)%order)) = some q ∧ q.1 % order = r) ↔
    Equation p r s z := by
  have gen : encode basePoint = generator := by decide
  have hG : Rep generator basePoint := gen ▸ encode_rep _
  constructor
  · intro check
    obtain ⟨a,ha,_⟩ := (pointMul_eq_iff basePoint (z*(s^(order-2)%order)%order) _).mp rfl
    obtain ⟨b,hb,_⟩ := (pointMul_eq_iff (some (residue p.1,residue p.2))
      (r*(s^(order-2)%order)%order) _).mp rfl
    exact ⟨a,b,ha,hb,(xTest (rep_add (rep_mul hG ha) (rep_mul (key_rep pk) hb)) r).mp check⟩
  · rintro ⟨a,b,ha,hb,h⟩
    exact (xTest (rep_add (rep_mul hG ha) (rep_mul (key_rep pk) hb)) r).mpr h

/-- ECDSA acceptance with the scalar pair supplied by Core's permissive DER parser. -/
def Accepts (sig key digest : ByteArray) : Prop :=
  digest.size = 32 ∧ ∃ rs, ECDSA.parseLaxDER sig = some rs ∧ ∃ p, ParsesKey key p ∧
    rs.1 ≠ 0 ∧ rs.2 ≠ 0 ∧ Equation p rs.1 rs.2 (Bip340.integer digest)

theorem verify_iff (sig key digest : ByteArray) : ECDSA.verify sig key digest = true ↔ Accepts sig key digest := by
  rw [verify_raw]
  constructor
  · rintro ⟨d,rs,der,p,key,r,s,h⟩
    exact ⟨d,rs,der,p,key,r,s,(equation_iff key ..).mp h⟩
  · rintro ⟨d,rs,der,p,key,r,s,h⟩
    exact ⟨d,rs,der,p,key,r,s,(equation_iff key ..).mpr h⟩

end LeanMiniscript.Bitcoin.EcdsaSpec
