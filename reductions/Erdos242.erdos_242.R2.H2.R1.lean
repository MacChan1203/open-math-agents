import OMAReductions.R_Erdos242_erdos_242_R2

-- Reduction Erdos242.erdos_242.R2.H2.R1 of step Erdos242.erdos_242.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos242_erdos_242_R2_H2_R1

-- Transfer the congruence to the complementary divisor by coprime cancellation.
def H1 : Prop :=
  ∀ a b d e : ℕ, Nat.Coprime a b → d * e = b * b → a ∣ b + d → a ∣ b + e

-- Write the residual fraction 4/n - 1/x in lowest terms a/b.
-- The lower cutoff is exact for x < y, even when x exceeds n/2.
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 24 = 1 →
    ∃ x a b d : ℕ, 1 ≤ x ∧ 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      4 * x * b = n * b + n * x * a ∧
      d ∣ b * b ∧ d < b ∧ a * x < b + d ∧ a ∣ b + d

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_R2.H2 := by
  intro transfer supply n hn hn24
  obtain ⟨x, a, b, d, hx, ha, hb, cop, remEq, hd, hdb, cut, divY⟩ :=
    supply n hn hn24
  obtain ⟨e, he⟩ := hd
  obtain ⟨y, hy⟩ := divY
  obtain ⟨z, hz⟩ := transfer a b d e cop he.symm ⟨y, hy⟩
  have hbe : b < e := by
    by_contra! h
    have hlt := calc
      d * e ≤ d * b := Nat.mul_le_mul_left d h
      _ < b * b := Nat.mul_lt_mul_of_pos_right hdb hb
    exact (Nat.ne_of_lt hlt) he.symm
  have hxy : x < y := by
    have h : a * x < a * y := by rw [← hy]; exact cut
    exact Nat.lt_of_mul_lt_mul_left h
  have hyz : y < z := by
    have h : a * y < a * z := by
      rw [← hy, ← hz]
      omega
    exact Nat.lt_of_mul_lt_mul_left h
  have pair : a * y * z = b * (y + z) := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      a * (a * y * z) = (a * y) * (a * z) := by ring
      _ = (b + d) * (b + e) := by rw [hy, hz]
      _ = b * (b + d + (b + e)) := by
        calc
          _ = b*b + b*d + b*e + d*e := by ring
          _ = _ := by rw [← he]; ring
      _ = a * (b * (y + z)) := by rw [hy, hz]; ring
  have cleared : 4*x*y*z = n*y*z + n*x*z + n*x*y := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc
      b * (4*x*y*z) = (4*x*b)*y*z := by ring
      _ = n*b*y*z + n*x*(a*y*z) := by rw [remEq]; ring
      _ = b * (n*y*z + n*x*z + n*x*y) := by rw [pair]; ring
  have hq : 4*(x : ℚ)*y*z = (n : ℚ)*y*z + n*x*z + n*x*y := by
    exact_mod_cast cleared
  refine ⟨x, y, z, hx, hxy, hyz, ?_⟩
  have hn' : 0 < n := by omega
  have hx' : 0 < x := hx
  have hy' : 0 < y := hx'.trans hxy
  have hz' : 0 < z := hy'.trans hyz
  field_simp
  linarith only [hq]

end OMA.R_Erdos242_erdos_242_R2_H2_R1
