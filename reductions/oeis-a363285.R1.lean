import OMAStatements.S_oeis_a363285

/-!
A363285. Peel off the power of two. Try one prime, then factor a
shifted product to find two primes. Only the exceptional indices need
a search over general odd parts. The last test is normalized to unit
error, independently of the index.

The one-prime family is in the OEIS A363285 comments. The odd-part
identity and the two-prime factorization use the ideas of LTS notes
#567113 and #775333, respectively.
-/

namespace OMA.R_oeis_a363285_R1

open ArithmeticFunction

/-- Finite coverage by single primes. The exponent r may exceed n. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ r p : ℕ, n ≤ r ∧ p.Prime ∧ p ≠ 2 ∧
    |(2 : ℤ) ^ (r + 1) - 1 - p| = 2 ^ n

/-- Decode a shifted factorization into an odd part with two prime factors.
The two factors can have different sizes and the sign is unrestricted. -/
def H2 : Prop :=
  ∀ n r p q : ℕ, n ≤ r → p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
    |(2 ^ (r + 1) - 1 : ℤ) * 2 ^ (r + 1) -
      (p - (2 ^ (r + 1) - 1 : ℤ)) * (q - (2 ^ (r + 1) - 1 : ℤ))| = 2 ^ n →
    ∃ u : ℕ, 0 < u ∧ Nat.Coprime 2 u ∧
      |(2 ^ (r + 1) - 1 : ℤ) * ((sigma 1 u : ℤ) - u) - u| = 2 ^ n

/-- Residual problem. Find an odd u whose normalized divisor sum d
is one away from a power-of-two multiple of its proper-divisor sum.
The two exclusions remove all indices already covered by the prime tests. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n →
    (¬ ∃ r p : ℕ, n ≤ r ∧ p.Prime ∧ p ≠ 2 ∧
      |(2 : ℤ) ^ (r + 1) - 1 - p| = 2 ^ n) →
    (¬ ∃ r p q : ℕ, n ≤ r ∧ p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      |(2 ^ (r + 1) - 1 : ℤ) * 2 ^ (r + 1) -
        (p - (2 ^ (r + 1) - 1 : ℤ)) * (q - (2 ^ (r + 1) - 1 : ℤ))| = 2 ^ n) →
    ∃ j u d : ℕ, 0 < u ∧ Nat.Coprime 2 u ∧ (sigma 1 u : ℤ) = 2 ^ n * d ∧
      |(2 : ℤ) ^ (j + 1) * ((sigma 1 u : ℤ) - u) - d| = 1

lemma sigma_two (r : ℕ) : (sigma 1 (2 ^ r) : ℤ) = 2 ^ (r + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_pow, Nat.cast_ofNat,
      pow_succ (2 : ℤ) (r + 1)]
    ring

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using
    (sigma_one_apply_prime_pow (i := 1) hp)

lemma odd_prime {p : ℕ} (hp : p.Prime) (h : p ≠ 2) : Nat.Coprime 2 p := by
  exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
    h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a363285.main := by
  intro hsmall hpair hrest n
  by_cases hz : n = 0
  · subst n
    exact ⟨1, by decide, by simp, by rw [sigma_one]; norm_num⟩
  have finish : ∀ r u : ℕ, n ≤ r → 0 < u → Nat.Coprime 2 u →
      |(2 ^ (r + 1) - 1 : ℤ) * ((sigma 1 u : ℤ) - u) - u| = 2 ^ n →
      ∃ k : ℕ, 0 < k ∧ 2 ^ n ∣ k ∧ |(sigma 1 k : ℤ) - 2 * k| = 2 ^ n := by
    intro r u hr hu hc he
    refine ⟨2 ^ r * u, by positivity, (Nat.pow_dvd_pow 2 hr).mul_right u, ?_⟩
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left r), Nat.cast_mul,
      sigma_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← he]
    congr 1
    rw [pow_succ]
    ring
  by_cases h : ∃ r p : ℕ, n ≤ r ∧ p.Prime ∧ p ≠ 2 ∧
      |(2 : ℤ) ^ (r + 1) - 1 - p| = 2 ^ n
  · obtain ⟨r, p, hr, hp, ho, he⟩ := h
    apply finish r p hr hp.pos (odd_prime hp ho)
    rw [sigma_prime hp, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one]
    exact he
  have hn : 100 < n := lt_of_not_ge fun hle => h (hsmall n (by omega) hle)
  by_cases ht : ∃ r p q : ℕ, n ≤ r ∧ p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧
      |(2 ^ (r + 1) - 1 : ℤ) * 2 ^ (r + 1) -
        (p - (2 ^ (r + 1) - 1 : ℤ)) * (q - (2 ^ (r + 1) - 1 : ℤ))| = 2 ^ n
  · obtain ⟨r, p, q, hr, hp, hq, po, qo, ne, he⟩ := ht
    obtain ⟨u, hu, hc, hval⟩ := hpair n r p q hr hp hq po qo ne he
    exact finish r u hr hu hc hval
  obtain ⟨j, u, d, hu, hc, hd, hunit⟩ := hrest n hn h ht
  apply finish (n + j) u (by omega) hu hc
  have eqn : (2 ^ (n + j + 1) - 1 : ℤ) * ((sigma 1 u : ℤ) - u) - u =
      2 ^ n * (2 ^ (j + 1) * ((sigma 1 u : ℤ) - u) - d) := by
    rw [hd, Nat.add_assoc, pow_add]
    ring
  rw [eqn, abs_mul, hunit, mul_one, abs_of_nonneg (by positivity)]

end OMA.R_oeis_a363285_R1
