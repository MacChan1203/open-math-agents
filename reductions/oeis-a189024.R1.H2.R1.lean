import OMAReductions.R_oeis_a189024_R1

-- A189024. Check an integer interval, then test only the ends of prime gaps.
-- Credit: @MacChan1203

namespace OMA.R_oeis_a189024_R1_H2_R1

/-- An integer certificate for the next 95000 arguments. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 100000 →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p)^2 < n

/-- At a prime q, find an earlier prime p such that the number d of integers
strictly between them satisfies d * (d - 1) < p. The nearest prime suffices
whenever any prime does, since moving p to the right decreases the product. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 100001 < q →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ (q - p - 1) * (q - p - 2) < p

/-- The endpoint test propagates back across the whole interval. -/
lemma inside_gap {p n q : ℕ} (hl : p ≤ n) (hr : n < q)
    (h : (q - p - 1) * (q - p - 2) < p) : (n - p)^2 < n := by
  have hmul : (n - p) * (n - p - 1) < p :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) h
  have heq : (n - p)^2 = (n - p) * (n - p - 1) + (n - p) := by
    cases n - p with
    | zero => rfl
    | succ d => rw [Nat.succ_sub_one, pow_two, Nat.mul_succ]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a189024_R1.H2 := by
  intro hsmall hgap n hn
  have hex : ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n - p)^2 < n := by
    by_cases hb : n ≤ 100000
    · exact hsmall n hn hb
    have hq : ∃ q : ℕ, n + 1 ≤ q ∧ q.Prime := Nat.exists_infinite_primes (n + 1)
    obtain ⟨hnq, hprime⟩ := Nat.find_spec hq
    obtain ⟨p, hp, hpq, hd⟩ := hgap (Nat.find hq) hprime (by omega)
    have hpn : p ≤ n := by
      by_contra h
      exact Nat.not_le_of_lt hpq (Nat.find_min' hq ⟨by omega, hp⟩)
    exact ⟨p, hp, hpn, inside_gap hpn hnq hd⟩
  obtain ⟨p, hp, hpn, hs⟩ := hex
  refine ⟨p, hp, sub_lt_comm.mp ?_, hpn⟩
  apply Real.lt_sqrt_of_sq_lt
  rw [← Nat.cast_sub hpn, ← Nat.cast_pow]
  exact Nat.cast_lt.mpr hs

end OMA.R_oeis_a189024_R1_H2_R1
