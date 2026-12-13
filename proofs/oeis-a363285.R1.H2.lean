import OMAReductions.R_oeis_a363285_R1

open ArithmeticFunction OMA.R_oeis_a363285_R1

/-- The shifted product accounts for all four divisors of the odd part. -/
theorem OMA.solution : OMA.R_oeis_a363285_R1.H2 := by
  intro n r p q _ hp hq po qo ne h
  have cop : Nat.Coprime p q :=
    hp.coprime_iff_not_dvd.mpr fun hd => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  refine ⟨p * q, Nat.mul_pos hp.pos hq.pos, (odd_prime hp po).mul_right (odd_prime hq qo), ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime cop, sigma_prime hp, sigma_prime hq,
    Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ← h]
  congr 1
  ring
