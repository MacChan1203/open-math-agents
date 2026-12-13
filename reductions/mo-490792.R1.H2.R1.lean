import OMAReductions.R_mo_490792_R1

/-!
# A base-seven Euler test for the second Leyland progression

For n congruent to 35 modulo 42, N = n^6 + 6^n is 1 modulo 4 and
minus one modulo 7. If N were prime, quadratic reciprocity would make
7 a quadratic nonresidue modulo N. The test below uses this single base
even on candidates with no small prime divisor.

The last step restricts the search to Euler survivors outside the initial
block, also discarding the two classes that have a factor 5.
The mod-5 observation was noted by Bill Dubuque at
https://math.stackexchange.com/questions/5052321 and used in the
sibling reduction mo-490792.R1.H1.R1.
-/

namespace OMA.R_mo_490792_R1_H2_R1

/-- The sign of the Euler test is fixed on this entire progression. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 42 = 35 → (n ^ 6 + 6 ^ n).Prime →
    n ^ 6 + 6 ^ n ∣ 7 ^ ((n ^ 6 + 6 ^ n) / 2) + 1

/-- Every candidate in the first 60 periods fails the same test. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 42 = 35 → n < 2520 →
    ¬ (n ^ 6 + 6 ^ n ∣ 7 ^ ((n ^ 6 + 6 ^ n) / 2) + 1)

/-- Only this infinite tail of potential Euler pseudoprimes or primes remains. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 42 = 35 → 2520 ≤ n → (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
    n ^ 6 + 6 ^ n ∣ 7 ^ ((n ^ 6 + 6 ^ n) / 2) + 1 → ¬ (n ^ 6 + 6 ^ n).Prime

theorem main : H1 → H2 → H3 → OMA.R_mo_490792_R1.H2 := by
  intro euler initial rest n hn hp
  have ht := euler n hn hp
  by_cases h : n < 2520
  · exact initial n hn h ht
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4 := by
    by_contra ho
    have hpow : n ^ 6 % 5 = 4 := by
      rw [Nat.pow_mod]
      rcases show n % 5 = 2 ∨ n % 5 = 3 by omega with he | he <;> rw [he]
    have hd : 5 ∣ n ^ 6 + 6 ^ n := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hpow, Nat.pow_mod]
      norm_num
    have hlarge : 5 < n ^ 6 + 6 ^ n := by
      have := Nat.pow_le_pow_left (by omega : 2 ≤ n) 6
      exact lt_of_lt_of_le (lt_of_lt_of_le (by decide : 5 < 2 ^ 6) this) (Nat.le_add_right _ _)
    exact Nat.not_prime_of_dvd_of_lt hd (by decide) hlarge hp
  exact rest n hn (by omega) h5 ht hp

end OMA.R_mo_490792_R1_H2_R1
