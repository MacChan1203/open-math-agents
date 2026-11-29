import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Choose.Factorization


/-! A certificate for the least aligned seven-row example in the event.
The theorem alignedSixDivides certifies divisibility at this endpoint.
The separate exhaustive search establishes minimality among aligned endpoints.
Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, Lean 4.33.1. -/

namespace Erdos396AlignedSix

def binaryExponent : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * binaryExponent bs + (if b then 1 else 0)

def binaryResidue (p a : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: bs =>
    let r := binaryResidue p a bs
    (r*r*(if b then a else 1)) % p

theorem binaryResidue_cast (p a : ℕ) (bs : List Bool) :
    (binaryResidue p a bs : ZMod p) = (a : ZMod p) ^ binaryExponent bs := by
  induction bs with
  | nil => simp [binaryResidue, binaryExponent]
  | cons b bs ih =>
    cases b <;> simp [binaryResidue, binaryExponent, ZMod.natCast_mod, Nat.cast_mul, ih,
      pow_add, two_mul]

theorem modular_certificate (p a e v : ℕ) (bs : List Bool)
    (he : binaryExponent bs = e) (hv : binaryResidue p a bs = v) :
    (a : ZMod p)^e = (v : ZMod p) := by
  rw [← he, ← hv, binaryResidue_cast]

theorem modular_ne_certificate (p a e v : ℕ) (bs : List Bool)
    (he : binaryExponent bs = e) (hv : binaryResidue p a bs = v)
    (hne : (v : ZMod p) ≠ 1) : (a : ZMod p)^e ≠ 1 := by
  exact fun h => hne ((modular_certificate p a e v bs he hv).symm.trans h)

theorem prime_2 : Nat.Prime 2 := by
  norm_num1

theorem prime_3 : Nat.Prime 3 := by
  norm_num1

theorem prime_5 : Nat.Prime 5 := by
  norm_num1

theorem prime_7 : Nat.Prime 7 := by
  norm_num1

theorem prime_11 : Nat.Prime 11 := by
  norm_num1

theorem prime_13 : Nat.Prime 13 := by
  norm_num1

theorem prime_17 : Nat.Prime 17 := by
  norm_num1

theorem prime_19 : Nat.Prime 19 := by
  norm_num1

theorem prime_23 : Nat.Prime 23 := by
  norm_num1

theorem prime_29 : Nat.Prime 29 := by
  norm_num1

theorem prime_31 : Nat.Prime 31 := by
  norm_num1

theorem prime_37 : Nat.Prime 37 := by
  norm_num1

theorem prime_59 : Nat.Prime 59 := by
  norm_num1

theorem prime_71 : Nat.Prime 71 := by
  norm_num1

theorem prime_89 : Nat.Prime 89 := by
  norm_num1

theorem prime_97 : Nat.Prime 97 := by
  norm_num1

theorem prime_101 : Nat.Prime 101 := by
  norm_num1

theorem prime_127 : Nat.Prime 127 := by
  norm_num1

theorem prime_131 : Nat.Prime 131 := by
  norm_num1

theorem prime_167 : Nat.Prime 167 := by
  norm_num1

theorem prime_193 : Nat.Prime 193 := by
  norm_num1

theorem prime_251 : Nat.Prime 251 := by
  norm_num1

theorem prime_317 : Nat.Prime 317 := by
  norm_num1

theorem prime_347 : Nat.Prime 347 := by
  norm_num1

theorem prime_373 : Nat.Prime 373 := by
  norm_num1

theorem prime_379 : Nat.Prime 379 := by
  norm_num1

theorem prime_503 : Nat.Prime 503 := by
  norm_num1

theorem prime_563 : Nat.Prime 563 := by
  norm_num1

theorem prime_2267 : Nat.Prime 2267 := by
  norm_num1

theorem prime_3761 : Nat.Prime 3761 := by
  norm_num1

theorem prime_3881 : Nat.Prime 3881 := by
  norm_num1

theorem prime_4241 : Nat.Prime 4241 := by
  norm_num1

theorem prime_5209 : Nat.Prime 5209 := by
  norm_num1

theorem prime_6521 : Nat.Prime 6521 := by
  norm_num1

theorem prime_6779 : Nat.Prime 6779 := by
  norm_num1

theorem prime_7723 : Nat.Prime 7723 := by
  norm_num1

theorem prime_24103 : Nat.Prime 24103 := by
  norm_num1

theorem prime_31873 : Nat.Prime 31873 := by
  norm_num1

theorem prime_40357 : Nat.Prime 40357 := by
  norm_num1

theorem prime_43223 : Nat.Prime 43223 := by
  norm_num1

theorem prime_57149 : Nat.Prime 57149 := by
  norm_num1

theorem prime_64453 : Nat.Prime 64453 := by
  norm_num1

theorem prime_100907 : Nat.Prime 100907 := by
  apply lucas_primality 100907 2
  · exact modular_certificate 100907 2 100906 1 [false, true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (13 * (3881))) := by simpa only [show 100907 - 1 = 2 * (13 * (3881)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_3881] at hprod
    have hc : q = 2 ∨ q = 13 ∨ q = 3881 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 100907 2 50453 100906 [true, false, true, false, true, false, false, false, true, false, true, false, false, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 100907 2 7762 8286 [false, true, false, false, true, false, true, false, false, true, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 100907 2 26 5709 [false, true, false, true, true] (by decide) (by decide) (by decide)

theorem prime_106501 : Nat.Prime 106501 := by
  apply lucas_primality 106501 2
  · exact modular_certificate 106501 2 106500 1 [false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (3 * (5 * (5 * (5 * (71))))))) := by simpa only [show 106501 - 1 = 2 * (2 * (3 * (5 * (5 * (5 * (71)))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_71] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 71 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 106501 2 53250 106500 [false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 106501 2 35500 105005 [false, false, true, true, false, true, false, true, false, true, false, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 106501 2 21300 37152 [false, false, true, false, true, true, false, false, true, true, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 106501 2 1500 83005 [false, false, true, true, true, false, true, true, true, false, true] (by decide) (by decide) (by decide)

theorem prime_149341 : Nat.Prime 149341 := by
  apply lucas_primality 149341 2
  · exact modular_certificate 149341 2 149340 1 [false, false, true, true, true, false, true, false, true, true, true, false, false, false, true, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (3 * (5 * (19 * (131)))))) := by simpa only [show 149341 - 1 = 2 * (2 * (3 * (5 * (19 * (131))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_19, Nat.prime_dvd_prime_iff_eq hq prime_131] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 19 ∨ q = 131 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 149341 2 74670 149340 [false, true, true, true, false, true, false, true, true, true, false, false, false, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149341 2 49780 97743 [false, false, true, false, true, true, true, false, false, true, false, false, false, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149341 2 29868 85422 [false, false, true, true, false, true, false, true, false, false, true, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149341 2 7860 26937 [false, false, true, false, true, true, false, true, false, true, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149341 2 1140 54397 [false, false, true, false, true, true, true, false, false, false, true] (by decide) (by decide) (by decide)

theorem prime_153991 : Nat.Prime 153991 := by
  apply lucas_primality 153991 13
  · exact modular_certificate 153991 13 153990 1 [false, true, true, false, false, false, false, true, true, false, false, true, true, false, true, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (3 * (3 * (5 * (29 * (59)))))) := by simpa only [show 153991 - 1 = 2 * (3 * (3 * (5 * (29 * (59))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_29, Nat.prime_dvd_prime_iff_eq hq prime_59] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 29 ∨ q = 59 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 153991 13 76995 153990 [true, true, false, false, false, false, true, true, false, false, true, true, false, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 153991 13 51330 92052 [false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 153991 13 30798 119207 [false, true, true, true, false, false, true, false, false, false, false, true, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 153991 13 5310 148351 [false, true, true, true, true, true, false, true, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 153991 13 2610 84155 [false, true, false, false, true, true, false, false, false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_233183 : Nat.Prime 233183 := by
  apply lucas_primality 233183 5
  · exact modular_certificate 233183 5 233182 1 [false, true, true, true, true, false, true, true, false, true, true, true, false, false, false, true, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (31 * (3761))) := by simpa only [show 233183 - 1 = 2 * (31 * (3761)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_31, Nat.prime_dvd_prime_iff_eq hq prime_3761] at hprod
    have hc : q = 2 ∨ q = 31 ∨ q = 3761 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 233183 5 116591 233182 [true, true, true, true, false, true, true, false, true, true, true, false, false, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 233183 5 7522 59614 [false, true, false, false, false, true, true, false, true, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 233183 5 62 155488 [false, true, true, true, true, true] (by decide) (by decide) (by decide)

theorem prime_259339 : Nat.Prime 259339 := by
  apply lucas_primality 259339 2
  · exact modular_certificate 259339 2 259338 1 [false, true, false, true, false, false, false, false, true, false, true, false, true, true, true, true, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (3 * (43223))) := by simpa only [show 259339 - 1 = 2 * (3 * (43223)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_43223] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 43223 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 259339 2 129669 259338 [true, false, true, false, false, false, false, true, false, true, false, true, true, true, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 259339 2 86446 233983 [false, true, true, true, false, true, false, true, true, false, false, false, true, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 259339 2 6 64 [false, true, true] (by decide) (by decide) (by decide)

theorem prime_383321 : Nat.Prime 383321 := by
  apply lucas_primality 383321 3
  · exact modular_certificate 383321 3 383320 1 [false, false, false, true, true, false, true, false, true, false, false, true, true, false, true, true, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (2 * (5 * (7 * (37 * (37))))))) := by simpa only [show 383321 - 1 = 2 * (2 * (2 * (5 * (7 * (37 * (37)))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_37] at hprod
    have hc : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 37 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 383321 3 191660 383320 [false, false, true, true, false, true, false, true, false, false, true, true, false, true, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 383321 3 76664 110535 [false, false, false, true, true, true, true, false, true, true, false, true, false, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 383321 3 54760 88775 [false, false, false, true, false, true, true, true, true, false, true, false, true, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 383321 3 10360 88696 [false, false, false, true, true, true, true, false, false, false, false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_664973 : Nat.Prime 664973 := by
  apply lucas_primality 664973 2
  · exact modular_certificate 664973 2 664972 1 [false, false, true, true, false, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (7 * (11 * (17 * (127)))))) := by simpa only [show 664973 - 1 = 2 * (2 * (7 * (11 * (17 * (127))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_17, Nat.prime_dvd_prime_iff_eq hq prime_127] at hprod
    have hc : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 17 ∨ q = 127 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 664973 2 332486 664972 [false, true, true, false, false, false, true, true, false, true, false, false, true, false, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 664973 2 94996 43274 [false, false, true, false, true, false, false, false, true, true, false, false, true, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 664973 2 60452 351609 [false, false, true, false, false, true, false, false, false, false, true, true, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 664973 2 39116 417156 [false, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 664973 2 5236 629268 [false, false, true, false, true, true, true, false, false, false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_923947 : Nat.Prime 923947 := by
  apply lucas_primality 923947 2
  · exact modular_certificate 923947 2 923946 1 [false, true, false, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (3 * (153991))) := by simpa only [show 923947 - 1 = 2 * (3 * (153991)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_153991] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 153991 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 923947 2 461973 923946 [true, false, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 923947 2 307982 795046 [false, true, true, true, false, false, false, false, true, true, false, false, true, true, false, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 923947 2 6 64 [false, true, true] (by decide) (by decide) (by decide)

theorem prime_1065011 : Nat.Prime 1065011 := by
  apply lucas_primality 1065011 2
  · exact modular_certificate 1065011 2 1065010 1 [false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (5 * (106501))) := by simpa only [show 1065011 - 1 = 2 * (5 * (106501)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_106501] at hprod
    have hc : q = 2 ∨ q = 5 ∨ q = 106501 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 1065011 2 532505 1065010 [true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 1065011 2 213002 708791 [false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 1065011 2 10 1024 [false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_1274921 : Nat.Prime 1274921 := by
  apply lucas_primality 1274921 3
  · exact modular_certificate 1274921 3 1274920 1 [false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, false, true, true, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (2 * (5 * (31873))))) := by simpa only [show 1274921 - 1 = 2 * (2 * (2 * (5 * (31873)))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_31873] at hprod
    have hc : q = 2 ∨ q = 5 ∨ q = 31873 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 1274921 3 637460 1274920 [false, false, true, false, true, false, false, false, false, true, false, true, true, true, false, true, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 1274921 3 254984 1009371 [false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 1274921 3 40 578112 [false, false, false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_43318943 : Nat.Prime 43318943 := by
  apply lucas_primality 43318943 5
  · exact modular_certificate 43318943 5 43318942 1 [false, true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, false, false, true, false, true, false, false, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (379 * (57149))) := by simpa only [show 43318943 - 1 = 2 * (379 * (57149)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_379, Nat.prime_dvd_prime_iff_eq hq prime_57149] at hprod
    have hc : q = 2 ∨ q = 379 ∨ q = 57149 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 43318943 5 21659471 43318942 [true, true, true, true, false, false, true, false, true, true, true, true, true, true, true, false, false, true, false, true, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 43318943 5 114298 12038650 [false, true, false, true, true, true, true, false, false, true, true, true, true, true, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 43318943 5 758 29037469 [false, true, true, false, true, true, true, true, false, true] (by decide) (by decide) (by decide)

theorem prime_48603791 : Nat.Prime 48603791 := by
  apply lucas_primality 48603791 11
  · exact modular_certificate 48603791 11 48603790 1 [false, true, true, true, false, false, false, true, false, true, false, false, false, true, false, true, true, false, true, false, false, true, true, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (5 * (89 * (97 * (563))))) := by simpa only [show 48603791 - 1 = 2 * (5 * (89 * (97 * (563)))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_89, Nat.prime_dvd_prime_iff_eq hq prime_97, Nat.prime_dvd_prime_iff_eq hq prime_563] at hprod
    have hc : q = 2 ∨ q = 5 ∨ q = 89 ∨ q = 97 ∨ q = 563 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 48603791 11 24301895 48603790 [true, true, true, false, false, false, true, false, true, false, false, false, true, false, true, true, false, true, false, false, true, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 48603791 11 9720758 8545751 [false, true, true, false, true, true, false, true, true, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 48603791 11 546110 12306701 [false, true, true, true, true, true, false, false, true, false, true, false, true, false, true, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 48603791 11 501070 9462784 [false, true, true, true, false, false, true, false, true, false, true, false, false, true, false, true, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 48603791 11 86330 13981602 [false, true, false, true, true, true, false, false, true, false, false, false, true, false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_117990599 : Nat.Prime 117990599 := by
  apply lucas_primality 117990599 11
  · exact modular_certificate 117990599 11 117990598 1 [false, true, true, false, false, false, true, true, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (11 * (23 * (233183)))) := by simpa only [show 117990599 - 1 = 2 * (11 * (23 * (233183))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_233183] at hprod
    have hc : q = 2 ∨ q = 11 ∨ q = 23 ∨ q = 233183 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 117990599 11 58995299 117990598 [true, true, false, false, false, true, true, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 117990599 11 10726418 58728801 [false, true, false, false, true, false, false, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 117990599 11 5130026 69730312 [false, true, false, true, false, true, false, false, true, true, true, false, false, false, true, false, false, true, true, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 117990599 11 506 102262174 [false, true, false, true, true, true, true, true, true] (by decide) (by decide) (by decide)

theorem prime_143677927 : Nat.Prime 143677927 := by
  apply lucas_primality 143677927 7
  · exact modular_certificate 143677927 7 143677926 1 [false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (3 * (3 * (7 * (503 * (2267)))))) := by simpa only [show 143677927 - 1 = 2 * (3 * (3 * (7 * (503 * (2267))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_503, Nat.prime_dvd_prime_iff_eq hq prime_2267] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 503 ∨ q = 2267 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 143677927 7 71838963 143677926 [true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 143677927 7 47892642 40602807 [false, true, false, false, false, true, false, true, false, false, false, true, false, false, true, true, false, true, false, true, true, false, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 143677927 7 20525418 36077294 [false, true, false, true, false, true, true, false, true, false, false, false, true, true, false, false, true, false, false, true, true, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 143677927 7 285642 12580700 [false, true, false, true, false, false, true, true, true, true, false, true, true, false, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 143677927 7 63378 111608420 [false, true, false, false, true, false, false, true, true, true, true, false, true, true, true, true] (by decide) (by decide) (by decide)

theorem prime_149273149 : Nat.Prime 149273149 := by
  apply lucas_primality 149273149 6
  · exact modular_certificate 149273149 6 149273148 1 [false, false, true, true, true, true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (3 * (193 * (64453))))) := by simpa only [show 149273149 - 1 = 2 * (2 * (3 * (193 * (64453)))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_193, Nat.prime_dvd_prime_iff_eq hq prime_64453] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 193 ∨ q = 64453 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 149273149 6 74636574 149273148 [false, true, true, true, true, false, false, false, true, false, true, true, true, false, true, true, false, true, false, false, true, true, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149273149 6 49757716 133318919 [false, false, true, false, true, false, false, false, false, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149273149 6 773436 134601868 [false, false, true, true, true, true, false, false, true, false, true, true, false, false, true, true, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 149273149 6 2316 28940241 [false, false, true, true, false, false, false, false, true, false, false, true] (by decide) (by decide) (by decide)

theorem prime_174050753 : Nat.Prime 174050753 := by
  apply lucas_primality 174050753 3
  · exact modular_certificate 174050753 3 174050752 1 [false, false, false, false, false, false, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (2 * (2 * (2 * (2 * (23 * (317 * (373))))))))) := by simpa only [show 174050753 - 1 = 2 * (2 * (2 * (2 * (2 * (2 * (23 * (317 * (373)))))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_23, Nat.prime_dvd_prime_iff_eq hq prime_317, Nat.prime_dvd_prime_iff_eq hq prime_373] at hprod
    have hc : q = 2 ∨ q = 23 ∨ q = 317 ∨ q = 373 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 174050753 3 87025376 174050752 [false, false, false, false, false, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true, false, true, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 174050753 3 7567424 100553365 [false, false, false, false, false, false, true, false, false, false, false, true, true, true, true, false, true, true, false, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 174050753 3 549056 31813291 [false, false, false, false, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 174050753 3 466624 165349266 [false, false, false, false, false, false, true, true, false, true, true, true, true, false, false, false, true, true, true] (by decide) (by decide) (by decide)

theorem prime_746719711 : Nat.Prime 746719711 := by
  apply lucas_primality 746719711 3
  · exact modular_certificate 746719711 3 746719710 1 [false, true, true, true, true, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (3 * (5 * (11 * (347 * (6521)))))) := by simpa only [show 746719711 - 1 = 2 * (3 * (5 * (11 * (347 * (6521))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_347, Nat.prime_dvd_prime_iff_eq hq prime_6521] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 347 ∨ q = 6521 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 746719711 3 373359855 746719710 [true, true, true, true, false, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 746719711 3 248906570 672626261 [false, true, false, true, false, false, true, false, true, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, true, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 746719711 3 149343942 138680712 [false, true, true, false, false, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 746719711 3 67883610 586195999 [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, true, true, true, false, true, false, false, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 746719711 3 2151930 3802849 [false, true, false, true, true, true, true, true, true, false, true, false, true, false, true, true, false, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 746719711 3 114510 687655539 [false, true, true, true, false, false, true, false, true, true, true, true, true, true, false, true, true] (by decide) (by decide) (by decide)

theorem prime_2534542949 : Nat.Prime 2534542949 := by
  apply lucas_primality 2534542949 2
  · exact modular_certificate 2534542949 2 2534542948 1 [false, false, true, false, false, true, true, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, false, false, true, true, true, false, true, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (7 * (71 * (1274921))))) := by simpa only [show 2534542949 - 1 = 2 * (2 * (7 * (71 * (1274921)))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_71, Nat.prime_dvd_prime_iff_eq hq prime_1274921] at hprod
    have hc : q = 2 ∨ q = 7 ∨ q = 71 ∨ q = 1274921 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 2534542949 2 1267271474 2534542948 [false, true, false, false, true, true, false, false, true, true, true, false, false, false, false, false, true, false, false, true, false, false, false, true, true, true, false, true, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 2534542949 2 362077564 862808060 [false, false, true, true, true, true, true, false, true, false, true, true, true, false, true, true, false, false, true, false, true, false, false, true, true, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 2534542949 2 35697788 1672906060 [false, false, true, true, true, true, true, false, false, false, true, false, true, true, false, true, false, false, false, false, false, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 2534542949 2 1988 376835357 [false, false, true, false, false, false, true, true, true, true, true] (by decide) (by decide) (by decide)

theorem prime_37580620279 : Nat.Prime 37580620279 := by
  apply lucas_primality 37580620279 3
  · exact modular_certificate 37580620279 3 37580620278 1 [false, true, true, false, true, true, true, true, true, false, false, false, false, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (3 * (6779 * (923947)))) := by simpa only [show 37580620279 - 1 = 2 * (3 * (6779 * (923947))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_6779, Nat.prime_dvd_prime_iff_eq hq prime_923947] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 6779 ∨ q = 923947 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 37580620279 3 18790310139 37580620278 [true, true, false, true, true, true, true, true, false, false, false, false, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 37580620279 3 12526873426 4768253575 [false, true, false, false, true, false, true, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 37580620279 3 5543682 34888199783 [false, true, false, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, true, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 37580620279 3 40674 6289949460 [false, true, false, false, false, true, true, true, false, true, true, true, true, false, false, true] (by decide) (by decide) (by decide)

theorem prime_56141350129 : Nat.Prime 56141350129 := by
  apply lucas_primality 56141350129 11
  · exact modular_certificate 56141350129 11 56141350128 1 [false, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (2 * (2 * (3 * (3 * (3 * (3 * (43318943))))))))) := by simpa only [show 56141350129 - 1 = 2 * (2 * (2 * (2 * (3 * (3 * (3 * (3 * (43318943)))))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_43318943] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 43318943 := by tauto
    rcases hc with rfl | rfl | rfl
    · exact modular_ne_certificate 56141350129 11 28070675064 56141350128 [false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 56141350129 11 18713783376 4398362134 [false, false, false, false, true, false, true, false, false, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 56141350129 11 1296 29884701876 [false, false, false, false, true, false, false, false, true, false, true] (by decide) (by decide) (by decide)

theorem prime_86792275961 : Nat.Prime 86792275961 := by
  apply lucas_primality 86792275961 3
  · exact modular_certificate 86792275961 3 86792275960 1 [false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, true, true, false, false, true, false, true, false, true, true, false, false, false, false, true, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (2 * (5 * (13 * (251 * (664973))))))) := by simpa only [show 86792275961 - 1 = 2 * (2 * (2 * (5 * (13 * (251 * (664973)))))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_251, Nat.prime_dvd_prime_iff_eq hq prime_664973] at hprod
    have hc : q = 2 ∨ q = 5 ∨ q = 13 ∨ q = 251 ∨ q = 664973 := by tauto
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 86792275961 3 43396137980 86792275960 [false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, true, true, true, false, false, true, false, true, false, true, true, false, false, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 86792275961 3 17358455192 41848854248 [false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 86792275961 3 6676328920 55312492381 [false, false, false, true, true, false, true, true, true, false, false, false, true, true, false, true, false, false, false, false, true, true, true, true, true, false, true, true, false, false, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 86792275961 3 345785960 52643427350 [false, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 86792275961 3 130520 72957531764 [false, false, false, true, true, false, true, true, true, false, true, true, true, true, true, true, true] (by decide) (by decide) (by decide)

theorem prime_224565400517 : Nat.Prime 224565400517 := by
  apply lucas_primality 224565400517 2
  · exact modular_certificate 224565400517 2 224565400516 1 [false, false, true, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (56141350129))) := by simpa only [show 224565400517 - 1 = 2 * (2 * (56141350129)) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_56141350129] at hprod
    have hc : q = 2 ∨ q = 56141350129 := by tauto
    rcases hc with rfl | rfl
    · exact modular_ne_certificate 224565400517 2 112282700258 224565400516 [false, true, false, false, false, true, true, true, true, false, false, true, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, true, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 224565400517 2 4 16 [false, false, true] (by decide) (by decide) (by decide)

theorem prime_287930565709 : Nat.Prime 287930565709 := by
  apply lucas_primality 287930565709 2
  · exact modular_certificate 287930565709 2 287930565708 1 [false, false, true, true, false, false, true, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, false, true, true, false, false, false, false, true] (by decide) (by decide)
  · intro q hq hd
    have hprod : q ∣ (2 * (2 * (3 * (167 * (143677927))))) := by simpa only [show 287930565709 - 1 = 2 * (2 * (3 * (167 * (143677927)))) by decide] using hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_167, Nat.prime_dvd_prime_iff_eq hq prime_143677927] at hprod
    have hc : q = 2 ∨ q = 3 ∨ q = 167 ∨ q = 143677927 := by tauto
    rcases hc with rfl | rfl | rfl | rfl
    · exact modular_ne_certificate 287930565709 2 143965282854 287930565708 [false, true, true, false, false, true, false, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, false, false, false, true, true, false, false, false, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 287930565709 2 95976855236 93672959052 [false, false, true, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, false, true, true, false, true, false, false, true, true, false, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 287930565709 2 1724135124 212874123492 [false, false, true, false, true, false, true, true, false, true, true, false, true, true, false, false, false, false, true, false, false, false, true, true, false, true, true, false, false, true, true] (by decide) (by decide) (by decide)
    · exact modular_ne_certificate 287930565709 2 2004 252084382208 [false, false, true, false, true, false, true, true, true, true, true] (by decide) (by decide) (by decide)

end Erdos396AlignedSix


namespace Erdos396AlignedSix

theorem primePowerDvdOfCarries (n p e b : ℕ) (hp : p.Prime) (hn : n + n ≠ 0)
    (hbound : n + n < p ^ b)
    (hcount : e ≤ ((Finset.Ico 1 b).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card) :
    p ^ e ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.log_lt_of_lt_pow hn hbound)]
  exact hcount

end Erdos396AlignedSix

namespace Erdos396AlignedSix

theorem alignedSixDvdOfPrimes
    (prime_2 : Nat.Prime 2)
    (prime_3 : Nat.Prime 3)
    (prime_5 : Nat.Prime 5)
    (prime_7 : Nat.Prime 7)
    (prime_11 : Nat.Prime 11)
    (prime_17 : Nat.Prime 17)
    (prime_23 : Nat.Prime 23)
    (prime_31 : Nat.Prime 31)
    (prime_71 : Nat.Prime 71)
    (prime_101 : Nat.Prime 101)
    (prime_167 : Nat.Prime 167)
    (prime_4241 : Nat.Prime 4241)
    (prime_5209 : Nat.Prime 5209)
    (prime_7723 : Nat.Prime 7723)
    (prime_24103 : Nat.Prime 24103)
    (prime_40357 : Nat.Prime 40357)
    (prime_100907 : Nat.Prime 100907)
    (prime_149341 : Nat.Prime 149341)
    (prime_259339 : Nat.Prime 259339)
    (prime_383321 : Nat.Prime 383321)
    (prime_1065011 : Nat.Prime 1065011)
    (prime_48603791 : Nat.Prime 48603791)
    (prime_117990599 : Nat.Prime 117990599)
    (prime_149273149 : Nat.Prime 149273149)
    (prime_174050753 : Nat.Prime 174050753)
    (prime_746719711 : Nat.Prime 746719711)
    (prime_2534542949 : Nat.Prime 2534542949)
    (prime_37580620279 : Nat.Prime 37580620279)
    (prime_86792275961 : Nat.Prime 86792275961)
    (prime_224565400517 : Nat.Prime 224565400517)
    (prime_287930565709 : Nat.Prime 287930565709)
    : Nat.descFactorial 43430692620486779999999 7 ∣ Nat.centralBinom 43430692620486779999999 := by
  have power2 : 2 ^ 4 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 2 4 77 prime_2 (by decide) (by decide) (by decide)
  have product0 : 16 ∣ Nat.centralBinom 43430692620486779999999 := power2
  have power3 : 3 ^ 2 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 3 2 49 prime_3 (by decide) (by decide) (by decide)
  have product1 : 144 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 16 (3 ^ 2) by decide).mul_dvd_of_dvd_of_dvd product0 power3
  have power5 : 5 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 5 1 33 prime_5 (by decide) (by decide) (by decide)
  have product2 : 720 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 144 (5 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product1 power5
  have power7 : 7 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 7 1 28 prime_7 (by decide) (by decide) (by decide)
  have product3 : 5040 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 720 (7 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product2 power7
  have power11 : 11 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 11 1 23 prime_11 (by decide) (by decide) (by decide)
  have product4 : 55440 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 5040 (11 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product3 power11
  have power17 : 17 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 17 1 19 prime_17 (by decide) (by decide) (by decide)
  have product5 : 942480 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 55440 (17 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product4 power17
  have power23 : 23 ^ 2 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 23 2 17 prime_23 (by decide) (by decide) (by decide)
  have product6 : 498571920 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 942480 (23 ^ 2) by decide).mul_dvd_of_dvd_of_dvd product5 power23
  have power31 : 31 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 31 1 16 prime_31 (by decide) (by decide) (by decide)
  have product7 : 15455729520 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 498571920 (31 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product6 power31
  have power71 : 71 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 71 1 13 prime_71 (by decide) (by decide) (by decide)
  have product8 : 1097356795920 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 15455729520 (71 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product7 power71
  have power101 : 101 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 101 1 12 prime_101 (by decide) (by decide) (by decide)
  have product9 : 110833036387920 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 1097356795920 (101 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product8 power101
  have power167 : 167 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 167 1 11 prime_167 (by decide) (by decide) (by decide)
  have product10 : 18509117076782640 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 110833036387920 (167 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product9 power167
  have power4241 : 4241 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 4241 1 7 prime_4241 (by decide) (by decide) (by decide)
  have product11 : 78497165522635176240 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 18509117076782640 (4241 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product10 power4241
  have power5209 : 5209 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 5209 1 7 prime_5209 (by decide) (by decide) (by decide)
  have product12 : 408891735207406633034160 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 78497165522635176240 (5209 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product11 power5209
  have power7723 : 7723 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 7723 1 6 prime_7723 (by decide) (by decide) (by decide)
  have product13 : 3157870871006801426922817680 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 408891735207406633034160 (7723 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product12 power7723
  have power24103 : 24103 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 24103 1 6 prime_24103 (by decide) (by decide) (by decide)
  have product14 : 76114161603876934793120674541040 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 3157870871006801426922817680 (24103 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product13 power24103
  have power40357 : 40357 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 40357 1 5 prime_40357 (by decide) (by decide) (by decide)
  have product15 : 3071739219847661457445971062452751280 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 76114161603876934793120674541040 (40357 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product14 power40357
  have power100907 : 100907 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 100907 1 5 prime_100907 (by decide) (by decide) (by decide)
  have product16 : 309959989457167974686500601998919773410960 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 3071739219847661457445971062452751280 (100907 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product15 power100907
  have power149341 : 149341 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 149341 1 5 prime_149341 (by decide) (by decide) (by decide)
  have product17 : 46289734785522922507656686403120677880966177360 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 309959989457167974686500601998919773410960 (149341 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product16 power149341
  have power259339 : 259339 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 259339 1 5 prime_259339 (by decide) (by decide) (by decide)
  have product18 : 12004733529542729200213177395098913480971887470365040 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 46289734785522922507656686403120677880966177360 (259339 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product17 power259339
  have power383321 : 383321 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 383321 1 5 prime_383321 (by decide) (by decide) (by decide)
  have product19 : 4601666461277848499754915372266710614439624877027797497840 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 12004733529542729200213177395098913480971887470365040 (383321 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product18 power383321
  have power1065011 : 1065011 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 1065011 1 4 prime_1065011 (by decide) (by decide) (by decide)
  have product20 : 4900825399591982708572482175533141738194959329908251640972076240 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 4601666461277848499754915372266710614439624877027797497840 (1065011 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product19 power1065011
  have power48603791 : 48603791 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 48603791 1 3 prime_48603791 (by decide) (by decide) (by decide)
  have product21 : 238198693449260212843070832010838134616604520524360711933213830405025840 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 4900825399591982708572482175533141738194959329908251640972076240 (48603791 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product20 power48603791
  have power117990599 : 117990599 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 117990599 1 3 prime_117990599 (by decide) (by decide) (by decide)
  have product22 : 28105206521095588620221420468387165995455802722777114493066347844573411472078160 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 238198693449260212843070832010838134616604520524360711933213830405025840 (117990599 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product21 power117990599
  have power149273149 : 149273149 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 149273149 1 3 prime_149273149 (by decide) (by decide) (by decide)
  have product23 : 4195352680699273443349016510569207219327407362751713905513552408688835692109832517325840 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 28105206521095588620221420468387165995455802722777114493066347844573411472078160 (149273149 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product22 power149273149
  have power174050753 : 174050753 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 174050753 1 3 prime_174050753 (by decide) (by decide) (by decide)
  have product24 : 730204293176277109367799165474002975136971405024679957295204648437255594904992508344447998357520 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 4195352680699273443349016510569207219327407362751713905513552408688835692109832517325840 (174050753 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product23 power174050753
  have power746719711 : 746719711 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 746719711 1 3 prime_746719711 (by decide) (by decide) (by decide)
  have product25 : 545257938771548915163038385548788679607419472975292965578967556766924099460589078288131297788055809076720 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 730204293176277109367799165474002975136971405024679957295204648437255594904992508344447998357520 (746719711 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product24 power746719711
  have power2534542949 : 2534542949 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 2534542949 1 3 prime_2534542949 (by decide) (by decide) (by decide)
  have product26 : 1381979664099703024735078125509025843390005113314824837117471923703364712706010751761592171194936147313890876047280 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 545257938771548915163038385548788679607419472975292965578967556766924099460589078288131297788055809076720 (2534542949 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product25 power2534542949
  have power37580620279 : 37580620279 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 37580620279 1 3 prime_37580620279 (by decide) (by decide) (by decide)
  have product27 : 51935652989830907769236715606153803807637504267352799185109737281139808702852516622843725722136057039854538834775486130791120 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 1381979664099703024735078125509025843390005113314824837117471923703364712706010751761592171194936147313890876047280 (37580620279 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product26 power37580620279
  have power86792275961 : 86792275961 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 86792275961 1 3 prime_86792275961 (by decide) (by decide) (by decide)
  have product28 : 4507613526508138873834731927222576329882326829825399269819860240172896117560725070613192399453026668991491909846225375741551026288266320 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 51935652989830907769236715606153803807637504267352799185109737281139808702852516622843725722136057039854538834775486130791120 (86792275961 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product27 power86792275961
  have power224565400517 : 224565400517 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 224565400517 1 3 prime_224565400517 (by decide) (by decide) (by decide)
  have product29 : 1012254036956147002662953906902065148924628640019635688206536265275390229967858542551174657967149185649956765199982857384050222097216922048361687440 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 4507613526508138873834731927222576329882326829825399269819860240172896117560725070613192399453026668991491909846225375741551026288266320 (224565400517 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product28 power224565400517
  have power287930565709 : 287930565709 ^ 1 ∣ Nat.centralBinom 43430692620486779999999 :=
    primePowerDvdOfCarries _ 287930565709 1 3 prime_287930565709 (by decide) (by decide) (by decide)
  have product30 : 291458877502002398901709047871303337990241657323597020573393526492167201590377115044047967350945848962190716255422748643691848322118760759872535721241039994960 ∣ Nat.centralBinom 43430692620486779999999 :=
    (show Nat.Coprime 1012254036956147002662953906902065148924628640019635688206536265275390229967858542551174657967149185649956765199982857384050222097216922048361687440 (287930565709 ^ 1) by decide).mul_dvd_of_dvd_of_dvd product29 power287930565709
  exact product30

end Erdos396AlignedSix

namespace Erdos396AlignedSix

theorem alignedSixDivides : Nat.descFactorial 43430692620486779999999 7 ∣ Nat.centralBinom 43430692620486779999999 :=
  alignedSixDvdOfPrimes
    prime_2
    prime_3
    prime_5
    prime_7
    prime_11
    prime_17
    prime_23
    prime_31
    prime_71
    prime_101
    prime_167
    prime_4241
    prime_5209
    prime_7723
    prime_24103
    prime_40357
    prime_100907
    prime_149341
    prime_259339
    prime_383321
    prime_1065011
    prime_48603791
    prime_117990599
    prime_149273149
    prime_174050753
    prime_746719711
    prime_2534542949
    prime_37580620279
    prime_86792275961
    prime_224565400517
    prime_287930565709

end Erdos396AlignedSix
#print axioms Erdos396AlignedSix.alignedSixDivides
