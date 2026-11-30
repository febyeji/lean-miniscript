import Lean

namespace LeanMiniscript.Bitcoin.LucasCertificate

/-- A prime has exactly the positive divisors one and itself. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem leastWitness {P : Nat → Prop} {m : Nat} (h : P m) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases small : ∃ j, j < m ∧ P j
    · obtain ⟨j, lt, hj⟩ := small
      exact ih j lt hj
    · exact ⟨m, h, fun j hj => by
        exact Nat.le_of_not_gt fun lt => small ⟨j, lt, hj⟩⟩

private theorem period_multiple {g k p e : Nat} (hp : 1 < p)
    (unit : g^k % p = 1) (divides : k ∣ e) : g^e % p = 1 := by
  obtain ⟨t, rfl⟩ := divides
  rw [Nat.pow_mul, Nat.pow_mod (g^k), unit, Nat.one_pow, Nat.mod_eq_of_lt hp]

private theorem period_divides {g k p e : Nat} (hp : 1 < p) (pos : 0 < k)
    (unit : g^k % p = 1) (least : ∀ j, 0 < j ∧ g^j % p = 1 → k ≤ j)
    (period : g^e % p = 1) : k ∣ e := by
  have decomp : g^e % p = g^(e%k) % p := by
    conv => lhs; rw [← Nat.div_add_mod e k]
    rw [Nat.pow_add, Nat.mul_mod, period_multiple hp unit (Nat.dvd_mul_right ..)]
    simp
  rw [decomp] at period
  apply Nat.dvd_of_mod_eq_zero
  have bound := Nat.mod_lt e pos
  by_cases zero : e%k = 0
  · exact zero
  · have := least (e%k) ⟨by omega, period⟩
    omega

private theorem find_factor {fs : List Nat} (prime : ∀ q ∈ fs, Prime q)
    {t : Nat} (large : 1 < t) (divides : t ∣ fs.prod) :
    ∃ q ∈ fs, q ∣ t := by
  induction fs with
  | nil =>
    have := Nat.le_of_dvd (by decide : 0 < 1) divides
    omega
  | cons q fs ih =>
    have hq := prime q (by simp)
    cases hq.2 (t.gcd q) (Nat.gcd_dvd_right ..) with
    | inl coprime =>
      obtain ⟨r, hr, rt⟩ := ih (fun r hr => prime r (by simp [hr]))
        (Nat.Coprime.dvd_of_dvd_mul_left coprime divides)
      exact ⟨r, by simp [hr], rt⟩
    | inr eq =>
      exact ⟨q, by simp, eq ▸ Nat.gcd_dvd_left t q⟩

private theorem length_le_of_subset {xs ys : List Nat}
    (distinct : xs.Nodup) (subset : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have hx : x ∈ ys := subset (by simp)
    have bound := ih tail (ys := ys.erase x) (by
      intro a ha
      apply (List.mem_erase_of_ne (a := a) (b := x) (by rintro rfl; exact fresh ha)).mpr
      exact subset (List.mem_cons_of_mem _ ha))
    have := List.length_erase_of_mem hx
    have pos := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- A full-order witness enumerates every nonzero residue modulo p. -/
private theorem powers_cover {g p k : Nat} (hp : 1 < p) (size : k+1 = p)
    (unit : g^k % p = 1) (least : ∀ j, 0 < j ∧ g^j % p = 1 → k ≤ j)
    {a : Nat} (pos : 0 < a) (bound : a < p) : ∃ i, g^i % p = a := by
  let val := fun (i : Nat) => g^i % p
  let residues := (List.range k).map val
  have shift (i t : Nat) : (val i * g^t) % p = val (i+t) := by
    simp [val, Nat.pow_add]
  have distinct (i j : Nat) (ij : i < j) (jk : j < k) : val i ≠ val j := by
    intro eq
    have left := shift i (k-i)
    have right := shift j (k-i)
    rw [show i+(k-i) = k by omega, eq] at left
    rw [left, show j+(k-i) = k+(j-i) by omega] at right
    change g^k % p = g^(k+(j-i)) % p at right
    rw [unit, Nat.pow_add, Nat.mul_mod, unit, Nat.one_mul, Nat.mod_mod] at right
    have := least (j-i) ⟨by omega, right.symm⟩
    omega
  have nodup : residues.Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem fun _ hj ij =>
      distinct _ _ ij (List.mem_range.mp hj)
  have nonzero : 0 ∉ residues := by
    intro h
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
    have ik := List.mem_range.mp hi
    have t := shift i (k-i)
    rw [eq, show i+(k-i) = k by omega] at t
    simp [val, unit] at t
  by_cases h : a ∈ residues
  · obtain ⟨i, _, eq⟩ := List.mem_map.mp h
    exact ⟨i,eq⟩
  · have d : (a :: 0 :: residues).Nodup := by simp [h, nonzero, nodup, Nat.ne_of_gt pos]
    have len := length_le_of_subset d (ys := List.range p) (by
      intro x hx
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hx with rfl | hx
      · exact bound
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.mod_lt _ (by omega))
    simp [residues] at len
    omega

/-- Lucas's criterion, with the Fermat identity for each nonzero residue.
The factors include multiplicities and multiply to p−1. -/
theorem certify {p g : Nat} (factors : List Nat) (hp : 1 < p)
    (prime : ∀ q ∈ factors, Prime q) (product : factors.prod = p-1)
    (unit : g^(p-1) % p = 1) (proper : ∀ q ∈ factors, g^((p-1)/q) % p ≠ 1) :
    Prime p ∧ ∀ a, 0 < a → a < p → a^(p-1) % p = 1 := by
  obtain ⟨k, ⟨positive, one⟩, least⟩ := leastWitness
    (P := fun j => 0 < j ∧ g^j % p = 1) (m := p-1) ⟨by omega, unit⟩
  have divides := period_divides hp positive one least unit
  obtain ⟨t, ht⟩ := divides
  have size : k+1=p := by
    by_cases big : 1 < t
    · obtain ⟨q, hq, qt⟩ := find_factor prime big (by
        rw [product, ht, Nat.mul_comm]; exact Nat.dvd_mul_right ..)
      have dk : k ∣ (p-1)/q := Nat.dvd_div_of_mul_dvd (by
        rw [ht, Nat.mul_comm q k]; exact Nat.mul_dvd_mul_left k qt)
      exact False.elim (proper q hq (period_multiple hp one dk))
    · have : t = 0 ∨ t = 1 := by omega
      obtain rfl | rfl := this <;> simp at ht <;> omega
  have fermat (a : Nat) (ha : 0 < a) (ap : a < p) : a^(p-1) % p = 1 := by
    obtain ⟨i, rfl⟩ := powers_cover hp size one least ha ap
    rw [← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm i]
    exact period_multiple hp unit (Nat.dvd_mul_right ..)
  refine ⟨⟨hp, ?_⟩, fermat⟩
  intro d dp
  have dp' := Nat.le_of_dvd (by omega : 0 < p) dp
  by_cases eq : d = p
  · exact Or.inr eq
  · have pos := Nat.pos_of_dvd_of_pos dp (by omega)
    have x := fermat d pos (by omega)
    have dividesPow : d ∣ d^(p-1) := by
      rw [show p-1 = (p-2)+1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left ..
    have := (Nat.dvd_mod_iff dp).mpr dividesPow
    rw [x] at this
    exact Or.inl (Nat.dvd_one.mp this)

end LeanMiniscript.Bitcoin.LucasCertificate
