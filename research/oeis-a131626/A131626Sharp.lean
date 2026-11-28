import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum.Prime

/-!
# A sharp bound for OEIS A131626

For positive x, take consecutive primes p, q, starting with 2, 3.
The sequence counts the initial prime values of 2*p*x + q before the
first nonprime. The largest possible count is eight. The index i in this
file starts at zero, so the ninth test has i = 8.

Original conjecture by Cino Hilliard (2007): https://oeis.org/A131626
-/

namespace A131626

noncomputable def row (x i : ℕ) : ℕ :=
  2 * Nat.nth Nat.Prime i * x + Nat.nth Nat.Prime (i + 1)

-- Mathlib supplies the first five values. The next five follow from
-- the count of smaller primes, which Lean evaluates directly.
@[local simp] private theorem prime5 : Nat.nth Nat.Prime 5 = 13 :=
  Nat.nth_count (by decide : Nat.Prime 13)
@[local simp] private theorem prime6 : Nat.nth Nat.Prime 6 = 17 :=
  Nat.nth_count (by decide : Nat.Prime 17)
@[local simp] private theorem prime7 : Nat.nth Nat.Prime 7 = 19 :=
  Nat.nth_count (by decide : Nat.Prime 19)
@[local simp] private theorem prime8 : Nat.nth Nat.Prime 8 = 23 :=
  Nat.nth_count (by decide : Nat.Prime 23)
@[local simp] private theorem prime9 : Nat.nth Nat.Prime 9 = 29 :=
  Nat.nth_count (by decide : Nat.Prime 29)

private theorem nonprime_of_three {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

/-- Every positive row contains a nonprime among its first nine tests. -/
theorem universal_bound (x : ℕ) (hx : 0 < x) :
    ∃ i : ℕ, i < 9 ∧ ¬ Nat.Prime (row x i) := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h
  · refine ⟨0, by decide, ?_⟩
    change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 0 * x + Nat.nth Nat.Prime 1)
    rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    apply nonprime_of_three <;> omega
  · refine ⟨8, by decide, ?_⟩
    change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 8 * x + Nat.nth Nat.Prime 9)
    rw [prime8, prime9]
    apply nonprime_of_three <;> omega
  · refine ⟨2, by decide, ?_⟩
    change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 2 * x + Nat.nth Nat.Prime 3)
    rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    apply nonprime_of_three <;> omega

private theorem row_pair (x i p q : ℕ)
    (hp : Nat.nth Nat.Prime i = p) (hq : Nat.nth Nat.Prime (i+1) = q) :
    row x i = 2 * p * x + q := by
  unfold row
  rw [hp, hq]

section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

private theorem test0 : Nat.Prime (row 2800192 0) := by
  rw [row_pair 2800192 0 2 3 Nat.nth_prime_zero_eq_two Nat.nth_prime_one_eq_three]
  norm_num

private theorem test1 : Nat.Prime (row 2800192 1) := by
  rw [row_pair 2800192 1 3 5 Nat.nth_prime_one_eq_three Nat.nth_prime_two_eq_five]
  norm_num

private theorem test2 : Nat.Prime (row 2800192 2) := by
  rw [row_pair 2800192 2 5 7 Nat.nth_prime_two_eq_five Nat.nth_prime_three_eq_seven]
  norm_num

private theorem test3 : Nat.Prime (row 2800192 3) := by
  rw [row_pair 2800192 3 7 11 Nat.nth_prime_three_eq_seven Nat.nth_prime_four_eq_eleven]
  norm_num

private theorem test4 : Nat.Prime (row 2800192 4) := by
  rw [row_pair 2800192 4 11 13 Nat.nth_prime_four_eq_eleven prime5]
  norm_num

private theorem test5 : Nat.Prime (row 2800192 5) := by
  rw [row_pair 2800192 5 13 17 prime5 prime6]
  norm_num

private theorem test6 : Nat.Prime (row 2800192 6) := by
  rw [row_pair 2800192 6 17 19 prime6 prime7]
  norm_num

private theorem test7 : Nat.Prime (row 2800192 7) := by
  rw [row_pair 2800192 7 19 23 prime7 prime8]
  norm_num

private theorem test8 : ¬ Nat.Prime (row 2800192 8) := by
  rw [row_pair 2800192 8 23 29 prime8 prime9]
  norm_num

end

/-- At x = 2800192 the first eight tests succeed and the ninth fails. -/
theorem sharp_example :
    (∀ i : ℕ, i < 8 → Nat.Prime (row 2800192 i)) ∧ ¬ Nat.Prime (row 2800192 8) := by
  refine ⟨?_, test8⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5
  · exact test6
  · exact test7

end A131626

#print axioms A131626.universal_bound
#print axioms A131626.sharp_example
