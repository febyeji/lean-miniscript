import LeanMiniscript.Bitcoin.LucasCertificate
import LeanMiniscript.Bitcoin.Secp256k1AffineProofs

namespace LeanMiniscript.Bitcoin.Secp256k1

open LucasCertificate

/-! Complete Lucas–Pratt certificates for the coordinate and scalar moduli.
Each row gives the number, the witness, and the certified factors of its
predecessor with multiplicity. The kernel evaluates only modular powers. -/

private structure Node where
  value : Nat
  prime : Prime value
  fermat : ∀ a, 0 < a → a < value → a^(value-1) % value = 1

private def certifyNode (p g : Nat) (fs : List Node)
    (hp : 1 < p := by decide +kernel)
    (product : (fs.map Node.value).prod = p-1 := by decide +kernel)
    (one : powMod g (p-1) p = 1 := by decide +kernel)
    (shorter : fs.all (fun q => powMod g ((p-1)/q.value) p != 1) := by decide +kernel) :
    Node := by
  have cert := LucasCertificate.certify (g := g) (fs.map Node.value) hp (by
    intro q h
    obtain ⟨node, _, rfl⟩ := List.mem_map.mp h
    exact node.prime) product (powMod_eq .. ▸ one) (by
    intro q h
    obtain ⟨node, hn, rfl⟩ := List.mem_map.mp h
    simpa [powMod_eq] using List.all_eq_true.mp shorter node hn)
  exact ⟨p,cert.1,cert.2⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def p2 := certifyNode 2 1 []
private def p3 := certifyNode 3 2 [p2]
private def p5 := certifyNode 5 2 [p2, p2]
private def p7 := certifyNode 7 3 [p2, p3]
private def p11 := certifyNode 11 2 [p2, p5]
private def p13 := certifyNode 13 2 [p2, p2, p3]
private def p17 := certifyNode 17 3 [p2, p2, p2, p2]
private def p19 := certifyNode 19 2 [p2, p3, p3]
private def p23 := certifyNode 23 5 [p2, p11]
private def p29 := certifyNode 29 2 [p2, p2, p7]
private def p31 := certifyNode 31 3 [p2, p3, p5]
private def p37 := certifyNode 37 2 [p2, p2, p3, p3]
private def p41 := certifyNode 41 6 [p2, p2, p2, p5]
private def p53 := certifyNode 53 2 [p2, p2, p13]
private def p59 := certifyNode 59 2 [p2, p29]
private def p67 := certifyNode 67 2 [p2, p3, p11]
private def p73 := certifyNode 73 5 [p2, p2, p2, p3,
    p3]
private def p83 := certifyNode 83 2 [p2, p41]
private def p97 := certifyNode 97 5 [p2, p2, p2, p2,
    p2, p3]
private def p101 := certifyNode 101 2 [p2, p2, p5, p5]
private def p103 := certifyNode 103 5 [p2, p3, p17]
private def p109 := certifyNode 109 6 [p2, p2, p3, p3,
    p3]
private def p113 := certifyNode 113 3 [p2, p2, p2, p2,
    p7]
private def p131 := certifyNode 131 2 [p2, p5, p13]
private def p149 := certifyNode 149 2 [p2, p2, p37]
private def p199 := certifyNode 199 3 [p2, p3, p3, p11]
private def p239 := certifyNode 239 7 [p2, p7, p17]
private def p271 := certifyNode 271 6 [p2, p3, p3, p3,
    p5]
private def p293 := certifyNode 293 2 [p2, p2, p73]
private def p419 := certifyNode 419 2 [p2, p11, p19]
private def p443 := certifyNode 443 2 [p2, p13, p17]
private def p461 := certifyNode 461 2 [p2, p2, p5, p23]
private def p631 := certifyNode 631 3 [p2, p3, p3, p5,
    p7]
private def p797 := certifyNode 797 2 [p2, p2, p199]
private def p887 := certifyNode 887 5 [p2, p443]
private def p971 := certifyNode 971 6 [p2, p5, p97]
private def p1373 := certifyNode 1373 2 [p2, p2, p7, p7,
    p7]
private def p1409 := certifyNode 1409 3 [p2, p2, p2, p2,
    p2, p2, p2, p11]
private def p1627 := certifyNode 1627 3 [p2, p3, p271]
private def p1871 := certifyNode 1871 14 [p2, p5, p11, p17]
private def p2011 := certifyNode 2011 3 [p2, p3, p5, p67]
private def p2621 := certifyNode 2621 2 [p2, p2, p5, p131]
private def p2657 := certifyNode 2657 3 [p2, p2, p2, p2,
    p2, p83]
private def p2731 := certifyNode 2731 3 [p2, p3, p5, p7,
    p13]
private def p2861 := certifyNode 2861 2 [p2, p2, p5, p11,
    p13]
private def p4051 := certifyNode 4051 10 [p2, p3, p3, p3,
    p3, p5, p5]
private def p4423 := certifyNode 4423 3 [p2, p3, p11, p67]
private def p5323 := certifyNode 5323 5 [p2, p3, p887]
private def p7723 := certifyNode 7723 3 [p2, p3, p3, p3,
    p11, p13]
private def p9349 := certifyNode 9349 2 [p2, p2, p3, p19,
    p41]
private def p13441 := certifyNode 13441 11 [p2, p2, p2, p2,
    p2, p2, p2, p3,
    p5, p7]
private def p16699 := certifyNode 16699 3 [p2, p3, p11, p11,
    p23]
private def p20113 := certifyNode 20113 10 [p2, p2, p2, p2,
    p3, p419]
private def p24809 := certifyNode 24809 6 [p2, p2, p2, p7,
    p443]
private def p28181 := certifyNode 28181 2 [p2, p2, p5, p1409]
private def p41201 := certifyNode 41201 3 [p2, p2, p2, p2,
    p5, p5, p103]
private def p85831 := certifyNode 85831 3 [p2, p3, p5, p2861]
private def p96557 := certifyNode 96557 2 [p2, p2, p101, p239]
private def p120233 := certifyNode 120233 3 [p2, p2, p2, p7,
    p19, p113]
private def p305873 := certifyNode 305873 3 [p2, p2, p2, p2,
    p7, p2731]
private def p1206781 := certifyNode 1206781 10 [p2, p2, p3, p5,
    p20113]
private def p1627771 := certifyNode 1627771 3 [p2, p3, p5, p29,
    p1871]
private def p4681609 := certifyNode 4681609 23 [p2, p2, p2, p3,
    p97, p2011]
private def p7240687 := certifyNode 7240687 3 [p2, p3, p1206781]
private def p13331831 := certifyNode 13331831 13 [p2, p5, p971, p1373]
private def p44706919 := certifyNode 44706919 6 [p2, p3, p797, p9349]
private def p107590001 := certifyNode 107590001 3 [p2, p2, p2, p2,
    p5, p5, p5, p5,
    p7, p29, p53]
private def p545358713 := certifyNode 545358713 5 [p2, p2, p2, p41,
    p59, p28181]
private def p297159362677 := certifyNode 297159362677 2 [p2, p2, p3, p3,
    p11, p461, p1627771]
private def p107361793816595537 := certifyNode 107361793816595537 3 [p2, p2, p2, p2,
    p16699, p85831, p4681609]
private def p173378833005251801 := certifyNode 173378833005251801 6 [p2, p2, p2, p5,
    p5, p2621, p24809, p13331831]
private def p174723607534414371449 := certifyNode 174723607534414371449 3 [p2, p2, p2, p17,
    p59, p4051, p120233, p44706919]
private def p22149492674086928081353 := certifyNode 22149492674086928081353 5 [p2, p2, p2, p3,
    p5323, p173378833005251801]
private def p132896956044521568488119 := certifyNode 132896956044521568488119 6 [p2, p3, p22149492674086928081353]
private def p29047611873442575647497758179 := certifyNode 29047611873442575647497758179 2 [p2, p293, p305873, p545358713,
    p297159362677]
private def p341948486974166000522343609283189 := certifyNode 341948486974166000522343609283189 2 [p2, p2, p3, p3,
    p3, p109, p29047611873442575647497758179]
private def p255515944373312847190720520512484175977 := certifyNode 255515944373312847190720520512484175977 3 [p2, p2, p2, p7,
    p7, p11, p1627, p2657,
    p4423, p41201, p96557, p7240687,
    p107590001]
private def p205115282021455665897114700593932402728804164701536103180137503955397371 := certifyNode 205115282021455665897114700593932402728804164701536103180137503955397371 10 [p2, p3, p5, p29,
    p29, p31, p7723, p132896956044521568488119,
    p255515944373312847190720520512484175977]
private def scalar := certifyNode order 7 [p2, p2, p2, p2,
    p2, p2, p3, p149,
    p631, p107361793816595537, p174723607534414371449, p341948486974166000522343609283189]
private def coordinate := certifyNode field 3 [p2, p3, p7, p13441,
    p205115282021455665897114700593932402728804164701536103180137503955397371]

theorem field_prime : Prime field := coordinate.prime
theorem order_prime : Prime order := scalar.prime

theorem field_fermat (a : Nat) (pos : 0 < a) (bound : a < field) :
    a^(field-1) % field = 1 := coordinate.fermat a pos bound

theorem order_fermat (a : Nat) (pos : 0 < a) (bound : a < order) :
    a^(order-1) % order = 1 := scalar.fermat a pos bound

private theorem inverse_of_fermat {p a : Nat} (hp : 1 < p) (fermat : a^(p-1) % p = 1) :
    a * powMod a (p-2) p % p = 1 := by
  rw [powMod_eq, Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ,
    show (p-2).succ = p-1 by omega, fermat]

theorem field_inverse {a : Nat} (pos : 0 < a) (bound : a < field) :
    a * powMod a (field-2) field % field = 1 :=
  inverse_of_fermat field_prime.1 (field_fermat a pos bound)

theorem order_inverse {a : Nat} (pos : 0 < a) (bound : a < order) :
    a * powMod a (order-2) order % order = 1 :=
  inverse_of_fermat order_prime.1 (order_fermat a pos bound)

end LeanMiniscript.Bitcoin.Secp256k1
