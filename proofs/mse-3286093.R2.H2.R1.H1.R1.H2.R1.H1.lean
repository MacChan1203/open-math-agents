import OMAReductions.R_mse_3286093_R2_H2_R1_H1_R1_H2_R1

-- Step mse-3286093.R2.H2.R1.H1.R1.H2.R1.H1
-- Credit: @MacChan1203

open OMA.S_mse_3286093

namespace OMA.BinaryStrip

lemma mono {u v : ℕ} (h : u ≤ v) : L 2 u ≤ L 2 v :=
  Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2) h) (Nat.pow_le_pow_left h 2)

-- A strict gap between consecutive values excludes every possible exponent.
lemma separate (x k : ℕ) (h : L 2 k < x ∧ x < L 2 (k + 1)) (b : ℕ) : L 2 b ≠ x := by
  by_cases hb : b ≤ k
  · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (mono hb) h.1)
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h.2 (mono (Nat.lt_of_not_le hb)))

-- The logarithm only selects a candidate. The two inequalities are checked directly.
def lower (x : ℕ) : ℕ :=
  let j := Nat.log2 x
  if L 2 j < x then j else j - 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma gaps : ∀ m : ℕ, m < 27 → ∀ n : ℕ, n < 5 * m → 2 < m → m ≤ n →
    L 2 (lower (L m n)) < L m n ∧ L m n < L 2 (lower (L m n) + 1) := by
  decide +kernel

-- This also covers odd inputs and places no upper bound on b.
lemma noCollision (m n : ℕ) (hm : 2 < m) (hm' : m < 27) (hmn : m ≤ n)
    (hn : n < 5 * m) (b : ℕ) : L 2 b ≠ L m n :=
  separate (L m n) _ (gaps m hm' n hn hm hmn) b

-- Cubing makes the exponent comparison integral even in the extremal case d = 3.
lemma exterior {m n d : ℕ} (hm : 27 ≤ m) (hlo : 2 * m ≤ n) (hhi : n < 3 * m)
    (hd : 3 ≤ d) : (n ^ m) ^ d ≤ (m ^ n) ^ (d - 1) := by
  have hc : n ^ 3 ≤ m ^ 4 := by
    calc
      n ^ 3 ≤ (3 * m) ^ 3 := Nat.pow_le_pow_left hhi.le 3
      _ = 27 * m ^ 3 := Nat.mul_pow 3 m 3
      _ ≤ m * m ^ 3 := Nat.mul_le_mul_right _ hm
      _ = m ^ 4 := Nat.pow_succ'.symm
  have expo : 4 * (m * d) ≤ n * (d - 1) * 3 := by
    calc
      4 * (m * d) = m * (4 * d) := Nat.mul_left_comm _ _ _
      _ ≤ m * (2 * ((d - 1) * 3)) := Nat.mul_le_mul_left m (by omega)
      _ = 2 * m * (d - 1) * 3 := by ac_rfl
      _ ≤ n * (d - 1) * 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlo)
  by_contra h
  have hbad := Nat.pow_lt_pow_left (Nat.lt_of_not_le h) (by decide : 3 ≠ 0)
  apply Nat.not_le_of_lt hbad
  calc
    ((n ^ m) ^ d) ^ 3 = (n ^ 3) ^ (m * d) := by
      simp only [← Nat.pow_mul]
      rw [Nat.mul_comm (m * d) 3]
    _ ≤ (m ^ 4) ^ (m * d) := Nat.pow_le_pow_left hc _
    _ = m ^ (4 * (m * d)) := (Nat.pow_mul ..).symm
    _ ≤ m ^ (n * (d - 1) * 3) := Nat.pow_le_pow_right (by omega) expo
    _ = ((m ^ n) ^ (d - 1)) ^ 3 := by simp only [Nat.pow_mul]

end OMA.BinaryStrip

theorem OMA.solution : OMA.R_mse_3286093_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro m n b d hm hmn h5 h3 hd hp h
  by_cases small : m < 27
  · exact OMA.BinaryStrip.noCollision m n hm small hmn h5 b
  have he := OMA.BinaryStrip.exterior (Nat.le_of_not_lt small) (h.resolve_left small)
    (h3 (by omega)) hd
  exact False.elim (Nat.not_le_of_lt hp he)
