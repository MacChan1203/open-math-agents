import OMAReductions.R_Erdos930_erdos_930_R1_H2_R1

-- Reduction Erdos930.erdos_930.R1.H2.R1.H2.R1 of step Erdos930.erdos_930.R1.H2.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos930_erdos_930_R1_H2_R1_H2_R1

open Finset Erdos930

/- The large local witness and cancellation idea comes from @inflation,
   desk notes 606422 and 608300. We use the other endpoint as a geometric
   constraint and test the sum only at primes above half the minimum length. -/

/-- A one-block input, including blocks near the origin. -/
def H1 : Prop :=
  ∀ a b q : ℕ, 0 < a → a + 3 ≤ b + 1 → q.Prime →
    ∃ p : ℕ, p.Prime ∧ b + 1 - a < 2 * p ∧
      ¬ q ∣ (∏ m ∈ Icc a b, m).factorization p

/-- A large-prime sieve on configurations with bounded relative lengths.
For the last block an earlier right endpoint must exceed half its length.
The threshold is uniform in the prime exponent. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ k : ℕ, ∀ a b : Fin r → ℕ,
    (∀ i, 0 < a i ∧ a i + k ≤ b i + 1) →
    (∀ i j, i < j → b i < a j) →
    (∀ i, ∃ j, j ≠ i ∧ b i + 1 - a i < 2 * b j) →
    ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ k < 2 * p ∧
      ¬ q ∣ ∑ i : Fin r, (∏ m ∈ Icc (a i) (b i), m).factorization p

lemma block_ne {a b : ℕ} (ha : 0 < a) :
    (∏ m ∈ Icc a b, m) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun m hm =>
    (lt_of_lt_of_le ha (mem_Icc.mp hm).1).ne'

lemma below_prime {a b p : ℕ} (ha : 0 < a) (hb : b < p) :
    (∏ m ∈ Icc a b, m).factorization p = 0 := by
  rw [Nat.factorization_prod_apply (fun m hm =>
    (lt_of_lt_of_le ha (mem_Icc.mp hm).1).ne')]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨ham, hmb⟩ := mem_Icc.mp hm
  exact Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (not_le_of_gt (lt_of_le_of_lt hmb hb))
      (Nat.le_of_dvd (lt_of_lt_of_le ha ham) hd))

lemma partner {r p q : ℕ} (a b : Fin r → ℕ) (ha : ∀ i, 0 < a i)
    (hall : q ∣ ∑ j : Fin r, (∏ m ∈ Icc (a j) (b j), m).factorization p)
    (i : Fin r) (hi : ¬ q ∣ (∏ m ∈ Icc (a i) (b i), m).factorization p) :
    ∃ j, j ≠ i ∧ p ≤ b j := by
  by_contra h
  apply hi
  rw [Finset.sum_eq_single i] at hall
  · exact hall
  · intro j _ hji
    exact below_prime (ha j) (lt_of_not_ge fun hj => h ⟨j, hji, hj⟩)
  · simp

theorem main : H1 → H2 → OMA.R_Erdos930_erdos_930_R1_H2_R1.H2 := by
  intro hlocal hsieve
  unfold OMA.R_Erdos930_erdos_930_R1_H2_R1.H2
  intro r hr
  obtain ⟨k, hk⟩ := hsieve r hr
  refine ⟨max k 3, ?_⟩
  intro a b hlen hsep _ hpower
  obtain ⟨x, e, he, hxe⟩ := hpower
  obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have ha : ∀ i, 0 < a i := fun i => (hlen i).1
  have hall (p : ℕ) :
      q ∣ ∑ j : Fin r, (∏ m ∈ Icc (a j) (b j), m).factorization p := by
    have hd : q ∣ (∏ j : Fin r, ∏ m ∈ Icc (a j) (b j), m).factorization p := by
      rw [← hxe, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_of_dvd_left hqe _
    rw [Nat.factorization_prod_apply (fun j _ => block_ne (ha j))] at hd
    exact hd
  have hbound : ∀ i, ∃ j, j ≠ i ∧ b i + 1 - a i < 2 * b j := by
    intro i
    have hlen_i := (hlen i).2
    obtain ⟨p, _, hp, hbad⟩ := hlocal (a i) (b i) q (ha i) (by omega) hq
    obtain ⟨j, hji, hj⟩ := partner a b ha (hall p) i hbad
    exact ⟨j, hji, by omega⟩
  have hshort : ∀ i, 0 < a i ∧ a i + k ≤ b i + 1 := by
    intro i
    have hlen_i := (hlen i).2
    exact ⟨ha i, by omega⟩
  obtain ⟨p, _, _, hp⟩ := hk a b hshort hsep hbound q hq
  exact hp (hall p)

end OMA.R_Erdos930_erdos_930_R1_H2_R1_H2_R1
