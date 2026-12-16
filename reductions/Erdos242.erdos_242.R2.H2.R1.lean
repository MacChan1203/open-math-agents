import OMAReductions.R_Erdos242_erdos_242_R2

-- Reduction Erdos242.erdos_242.R2.H2.R1 of step Erdos242.erdos_242.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos242_erdos_242_R2_H2_R1

-- Decode complementary factors of B². This arithmetic lemma is independent
-- of the residue class and of the numerator of the original fraction.
def H1 : Prop :=
  ∀ B r x u v : ℕ, 0 < B → 0 < r → u * v = B ^ 2 → u < v →
    r * x < B + u → r ∣ B + u → r ∣ B + v →
    ∃ y z : ℕ, x < y ∧ y < z ∧ r * y * z = B * (y + z)

-- Only search when the first candidate x = (n+3)/4 has no cofactor
-- congruent to two modulo three. For each x the factor search is finite.
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 24 = 1 →
    (¬ ∃ d b : ℕ, n * ((n + 3) / 4) = d * b ∧ b % 3 = 2) →
    ∃ x r u v : ℕ, 0 < x ∧ 0 < r ∧ 4 * x = n + r ∧
      u * v = (n * x) ^ 2 ∧ u < v ∧ r * x < n * x + u ∧
      r ∣ n * x + u ∧ r ∣ n * x + v

-- If B = d*b with b = 2 mod 3, take u = d and v = d*b².
-- Both B+u and B+v are multiples of three.
lemma shortcut (n x d b : ℕ) (hn : 3 < n) (hx : 0 < x)
    (h : n * x = d * b) (hb : b % 3 = 2) :
    d * (d * b ^ 2) = (n * x) ^ 2 ∧ d < d * b ^ 2 ∧
    3 * x < n * x + d ∧ 3 ∣ n * x + d ∧ 3 ∣ n * x + d * b ^ 2 := by
  have hd : 0 < d := by
    by_contra! he
    have hp : 0 < n * x := Nat.mul_pos (by omega) hx
    rw [h, show d = 0 by omega, zero_mul] at hp
    omega
  have hb' : 1 < b := by omega
  have hs : 1 < b ^ 2 := by nlinarith
  have hk : 3 ∣ b + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h]
    ring
  · simpa using Nat.mul_lt_mul_of_pos_left hs hd
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn hx) (Nat.le_add_right _ _)
  · rw [h, show d * b + d = d * (b + 1) by ring]
    exact dvd_mul_of_dvd_right hk d
  · rw [h, show d * b + d * b ^ 2 = d * b * (b + 1) by ring]
    exact dvd_mul_of_dvd_right hk (d * b)

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R2.H2 := by
  intro decode search n hn hm
  have cert : ∃ x r u v : ℕ, 0 < x ∧ 0 < r ∧ 4 * x = n + r ∧
      u * v = (n * x) ^ 2 ∧ u < v ∧ r * x < n * x + u ∧
      r ∣ n * x + u ∧ r ∣ n * x + v := by
    by_cases h : ∃ d b : ℕ, n * ((n + 3) / 4) = d * b ∧ b % 3 = 2
    · obtain ⟨d, b, he, hb⟩ := h
      exact ⟨(n + 3) / 4, 3, d, d * b ^ 2, by omega, by decide, by omega,
        shortcut n ((n + 3) / 4) d b (by omega) (by omega) he hb⟩
    · exact search n hn hm h
  obtain ⟨x, r, u, v, hx, hr, he, hp, hl, ht, hu, hv⟩ := cert
  obtain ⟨y, z, hy, hz, eq⟩ :=
    decode (n * x) r x u v (Nat.mul_pos (by omega) hx) hr hp hl ht hu hv
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hq : (4 : ℚ) * x = n + (r : ℚ) := by exact_mod_cast he
  have hprod : (r : ℚ) * y * z = (n : ℚ) * x * (y + (z : ℚ)) := by
    exact_mod_cast eq
  have pn : 0 < n := by omega
  have nn : (n : ℚ) ≠ 0 := by positivity
  have xx : (x : ℚ) ≠ 0 := by positivity
  have py : 0 < y := by omega
  have yy : (y : ℚ) ≠ 0 := by positivity
  have pz : 0 < z := by omega
  have zz : (z : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (y : ℚ) * z * hq + hprod

end OMA.R_Erdos242_erdos_242_R2_H2_R1
