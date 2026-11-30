import OMAReductions.R_mse_3219050_R1_H3_R2

/-! A proper divisor from the factorization of a sum of odd powers. -/

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R2.H1 := by
  intro n a d ha hd odd divides prime
  obtain ⟨t, rfl⟩ := divides
  let b : ℕ := 2 ^ t
  have hb : 1 ≤ b := Nat.succ_le_of_lt (by dsimp [b]; positivity : 0 < b)
  have he : (2 : ℕ) ^ (d * t) = b ^ d := by
    rw [Nat.mul_comm d t, pow_mul]
  rw [he] at prime
  have factor : b + a ∣ b ^ d + a ^ d := Odd.nat_add_dvd_pow_add_pow b a odd
  have left_le : b ≤ b ^ d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hb (show 1 ≤ d by omega))
  have right_lt : a < a ^ d := by
    simpa only [pow_one] using (Nat.pow_lt_pow_right ha hd)
  rcases prime.eq_one_or_self_of_dvd (b + a) factor with h | h <;> omega
