import OMAStatements.S_oeis_a258037

/-!
# A258037 via half-primes and two local inequalities

Source: https://oeis.org/A258037, formula corrected on 13 November 2024.
Credit: @MacChan1203

For order n+1, subtract the constant sequence 1 from the primes. The last
summand, from the first prime, leaves a signed unit. Every other offset is
even. Thus a zero of the half-sum is allowed at odd n but fails at even n.
The two remaining tests refer only to three consecutive half-sums. They
require no search for the successor of a selected index.
-/

namespace OMA.R_oeis_a258037_R2

open OMA.S_oeis_a258037

/-- Exact integer normalization, keeping the exceptional prime 2 separate. -/
def H1 : Prop :=
  let T (n : ℕ) : ℤ :=
    ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * ((Nat.nth Nat.Prime (n + 1 - i) / 2 : ℕ) : ℤ) *
        (Nat.choose (n + 1) i : ℤ)
  ∀ n : ℕ, primeDifference (n + 2) = 2 * T n + (-1 : ℤ) ^ (n + 1)

/-- At an even start the middle half-sum may vanish. -/
def H2 : Prop :=
  let T (n : ℕ) : ℤ :=
    ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * ((Nat.nth Nat.Prime (n + 1 - i) / 2 : ℕ) : ℤ) *
        (Nat.choose (n + 1) i : ℤ)
  ∀ r : ℕ, 0 < T (2 * r) ∨ 0 ≤ T (2 * r + 1) ∨ 0 < T (2 * r + 2)

/-- At an odd start either endpoint may vanish. -/
def H3 : Prop :=
  let T (n : ℕ) : ℤ :=
    ∑ i ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ i * ((Nat.nth Nat.Prime (n + 1 - i) / 2 : ℕ) : ℤ) *
        (Nat.choose (n + 1) i : ℤ)
  ∀ r : ℕ, 0 ≤ T (2 * r + 1) ∨ 0 < T (2 * r + 2) ∨ 0 ≤ T (2 * r + 3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a258037.main := by
  intro hform he ho a b hab
  obtain ⟨⟨ha, _⟩, _, hab, hnext⟩ := hab
  by_contra hgap
  have block (j : ℕ) (hj : a < j + 2) (hb : j + 2 < b) :
      primeDifference (j + 2) ≤ 0 :=
    le_of_not_gt (fun hp => hnext (j + 2) hj hb ⟨by omega, hp⟩)
  let r := (a - 1) / 2
  have split : a = 2 * r + 1 ∨ a = 2 * r + 2 := by dsimp [r]; omega
  have sign (j : ℕ) :
      (-1 : ℤ) ^ (2 * r + j + 1) = (-1 : ℤ) ^ (j + 1) := by
    rw [Nat.add_assoc, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul]
  have e0 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by simpa using sign 0
  have e1 : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := (sign 1).trans (by decide)
  have e2 : (-1 : ℤ) ^ (2 * r + 2 + 1) = -1 := (sign 2).trans (by decide)
  have e3 : (-1 : ℤ) ^ (2 * r + 3 + 1) = 1 := (sign 3).trans (by decide)
  have m1 := block (2 * r + 1) (by omega) (by omega)
  have m2 := block (2 * r + 2) (by omega) (by omega)
  rw [hform _, e1] at m1
  rw [hform _, e2] at m2
  rcases split with hs | hs
  · have m0 := block (2 * r) (by omega) (by omega)
    rw [hform _, e0] at m0
    rcases he r with h | h | h <;> omega
  · have m3 := block (2 * r + 3) (by omega) (by omega)
    rw [hform _, e3] at m3
    rcases ho r with h | h | h <;> omega

end OMA.R_oeis_a258037_R2
