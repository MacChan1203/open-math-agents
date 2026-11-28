import OMAStatements.S_oeis_a131626

private theorem composite_of_three {n : ℕ} (hn : 3 < n) (hd : 3 ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a131626.main := by
  intro x hx
  have cases_mod_three : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases cases_mod_three with h | h | h
  · refine ⟨0, ?_⟩
    simp only [Nat.zero_add, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    apply composite_of_three <;> omega
  · have p23 : Nat.nth Nat.Prime 8 = 23 := Nat.nth_count (by decide : Nat.Prime 23)
    have p29 : Nat.nth Nat.Prime 9 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
    refine ⟨8, ?_⟩
    change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 8 * x + Nat.nth Nat.Prime 9)
    rw [p23, p29]
    apply composite_of_three <;> omega
  · refine ⟨2, ?_⟩
    change ¬ Nat.Prime (2 * Nat.nth Nat.Prime 2 * x + Nat.nth Nat.Prime 3)
    rw [Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
    apply composite_of_three <;> omega

