import OMAReductions.R_oeis_a136958_R1_H3_R2

/-! A two-digit sieve for the carry from any suffix ending in 48. -/

open OMA.S_oeis_a136958
open OMA.R_oeis_a136958_R1_H3_R2

namespace OMA.Carry48

set_option maxHeartbeats 2000000 in
lemma last_pair {x : ℕ} (h : UsesDigits0478 x) :
    x % 100 ∈ ([0, 4, 7, 8, 40, 44, 47, 48, 70, 74, 77, 78, 80, 84, 87, 88] : List ℕ) := by
  have digit (y : ℕ) (hy : UsesDigits0478 y) :
      y % 10 = 0 ∨ y % 10 = 4 ∨ y % 10 = 7 ∨ y % 10 = 8 := by
    by_cases h0 : y = 0
    · simp [h0]
    exact OMA.R_oeis_a136958_R1.uses_last y (Nat.pos_of_ne_zero h0) hy
  have h0 := digit x h
  have h1 := digit (x / 10) (parts h 1).2
  have hv : x % 100 = 10 * (x / 10 % 10) + x % 10 := by omega
  rw [hv]
  rcases h0 with u | u | u | u <;> rcases h1 with v | v | v | v <;>
    rw [u, v] <;> decide

/- None of the fifteen carry residues can be repaired by a legal pair. -/
set_option maxHeartbeats 4000000 in
lemma incompatible :
    ∀ a ∈ ([0, 4, 7, 8, 40, 44, 47, 48, 70, 74, 77, 78, 80, 84, 87, 88] : List ℕ),
    ∀ c ∈ ([1, 11, 17, 21, 31, 33, 41, 42, 45, 49, 51, 61, 71, 81, 91] : List ℕ),
    (c + 96 * a) % 100 ∉
      ([0, 4, 7, 8, 40, 44, 47, 48, 70, 74, 77, 78, 80, 84, 87, 88] : List ℕ) := by
  decide +kernel

lemma cross (a b q : ℕ) (hq : 0 < q) (hq0 : q % 100 = 0) (hb : b % 100 = 48) :
    (b + q * a) ^ 2 / q % 100 = (b ^ 2 / q % 100 + 96 * (a % 100)) % 100 := by
  have h96 : 2 * b % 100 = 96 := by
    rw [Nat.mul_mod, hb]
  rw [show (b + q * a) ^ 2 = b ^ 2 + q * (2 * b * a + q * a ^ 2) by ring,
    Nat.add_mul_div_left _ _ hq, Nat.add_mod (b ^ 2 / q),
    Nat.add_mod (2 * b * a), Nat.mul_mod q, hq0, zero_mul, add_zero, Nat.mod_mod,
    Nat.mul_mod (2 * b), h96]
  rw [Nat.add_mod (b ^ 2 / q % 100) (96 * (a % 100)), Nat.mod_mod]

end OMA.Carry48

theorem OMA.solution : OMA.R_oeis_a136958_R1_H3_R2.H1 := by
  intro k t hk hend ht hbad
  have hd : 100 ∣ 10 ^ t := pow_dvd_pow 10 ht
  have hp := OMA.Carry48.last_pair (parts hk.1 t).2
  have hs := OMA.Carry48.last_pair (parts hk.2 t).2
  have hx := OMA.Carry48.cross (k / 10 ^ t) (k % 10 ^ t) (10 ^ t) (by positivity)
    (Nat.mod_eq_zero_of_dvd hd) ((Nat.mod_mod_of_dvd k hd).trans hend)
  rw [Nat.mod_add_div] at hx
  rw [hx] at hs
  exact OMA.Carry48.incompatible _ hp _ hbad hs
