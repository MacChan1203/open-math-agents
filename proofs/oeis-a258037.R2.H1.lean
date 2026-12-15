import OMAReductions.R_oeis_a258037_R2

/-!
# The exact half-prime identity for A258037

Subtract the alternating binomial sum of the constant 1, which vanishes
in every positive order. In the remaining row the first prime contributes
one signed unit, and all earlier summands have even prime offsets.
-/

open OMA.S_oeis_a258037 Finset

private theorem half_prime (k : ℕ) (hk : 0 < k) :
    (Nat.nth Nat.Prime k : ℤ) = 2 * ((Nat.nth Nat.Prime k / 2 : ℕ) : ℤ) + 1 := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hk
  rw [Nat.nth_prime_zero_eq_two] at hlt
  have hmod := hp.mod_two_eq_one_iff_ne_two.mpr (ne_of_gt hlt)
  change Nat.nth Nat.Prime k % 2 = 1 at hmod
  omega

theorem PrimeDifference258037.normalization : OMA.R_oeis_a258037_R2.H1 := by
  unfold OMA.R_oeis_a258037_R2.H1
  dsimp only
  intro n
  let w (i : ℕ) := (-1 : ℤ) ^ i * (Nat.choose (n + 1) i : ℤ)
  have hz := Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hz
  change (∑ i ∈ range (n + 1), w i) + (-1 : ℤ) ^ (n + 1) = 0 at hz
  have hrow :
      (∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * (Nat.nth Nat.Prime (n + 1 - i) : ℤ) *
        (Nat.choose (n + 1) i : ℤ)) =
      2 * (∑ i ∈ range (n + 1), (-1 : ℤ) ^ i *
        ((Nat.nth Nat.Prime (n + 1 - i) / 2 : ℕ) : ℤ) * (Nat.choose (n + 1) i : ℤ)) +
      ∑ i ∈ range (n + 1), w i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    rw [half_prime (n + 1 - i) (by omega)]
    dsimp only [w]
    ring
  unfold primeDifference
  rw [sum_range_succ]
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - (n + 1) = 1 by omega,
    Nat.sub_self, Nat.nth_prime_zero_eq_two, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, mul_one,
    show ∀ i, n + 2 - i - 1 = n + 1 - i by intro i; omega]
  rw [hrow]
  omega

/-! An application of the identity: selected indices are unbounded.
Thus the gap question concerns an infinite sequence, and a tail with
no positive entries cannot make the adjacent-pair formulation vacuous. -/

namespace PrimeDifference258037

/-- For a nonnegative integer sequence, all sufficiently high differences
at a fixed index cannot be strictly negative. Negativity propagates one
column to the right by Pascal's rule. The row below it then decreases
by at least one at every step, and eventually becomes negative too. -/
theorem no_negative_tail (f : ℕ → ℤ) (hf : ∀ j, 0 ≤ f j) (k j : ℕ) :
    ¬ ∀ n ≥ k, (fwdDiff (1 : ℕ))^[n] f j < 0 := by
  induction k generalizing j with
  | zero =>
    intro h
    exact (not_lt_of_ge (hf j)) (h 0 le_rfl)
  | succ k ih =>
    intro h
    let D := fun n t : ℕ => (fwdDiff (1 : ℕ))^[n] f t
    have diff (n t : ℕ) : D (n + 1) t = D n (t + 1) - D n t := by
      dsimp only [D]
      rw [Function.iterate_succ_apply']
      rfl
    have right (d n : ℕ) (hn : k + 1 ≤ n) : D n (j + d) < 0 := by
      induction d generalizing n with
      | zero => exact h n hn
      | succ d hd =>
        have h0 := hd n hn
        have h1 := hd (n + 1) (by omega)
        rw [diff] at h1
        exact lt_trans (sub_neg.mp h1) h0
    have drop (d : ℕ) : D k (j + d) ≤ D k j - (d : ℤ) := by
      induction d with
      | zero => simp
      | succ d hd =>
        have h1 := right d (k + 1) le_rfl
        rw [diff] at h1
        rw [← Nat.add_assoc]
        omega
    let d := (D k j).toNat + 1
    apply ih (j + d)
    intro n hn
    rcases hn.eq_or_lt with eq | lt
    · subst n
      change D k (j + d) < 0
      have hle := drop d
      dsimp only [d] at hle ⊢
      omega
    · exact right d n lt

theorem prime_row (n : ℕ) :
    (fwdDiff (1 : ℕ))^[n] (fun j => (Nat.nth Nat.Prime j : ℤ)) 0 =
      primeDifference (n + 1) := by
  rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect]
  unfold primeDifference
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi', Nat.choose_symm hi',
    nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_id, Nat.cast_id, show n + 1 - i - 1 = n - i by omega]
  ring

theorem unbounded (N : ℕ) : ∃ k > N, inA258037 k := by
  by_contra h
  apply no_negative_tail (fun j => (Nat.nth Nat.Prime j : ℤ))
    (fun j => Int.natCast_nonneg _) (N + 1) 0
  intro n hn
  rw [prime_row]
  have hle : primeDifference (n + 1) ≤ 0 :=
    le_of_not_gt fun hp => h ⟨n + 1, by omega, by omega, hp⟩
  obtain _ | m := n
  · omega
  have hform := normalization m
  change primeDifference (m + 2) ≤ 0 at hle
  change primeDifference (m + 2) < 0
  have unit : (-1 : ℤ) ^ (m + 1) = 1 ∨ (-1 : ℤ) ^ (m + 1) = -1 := by
    rcases Nat.even_or_odd (m + 1) with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  rcases unit with hu | hu <;> rw [hu] at hform <;> omega

end PrimeDifference258037

theorem OMA.solution : OMA.R_oeis_a258037_R2.H1 := by
  exact PrimeDifference258037.normalization
