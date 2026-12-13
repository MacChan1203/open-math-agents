import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro k M T t i hM hT hi
  have hshift : M * t ≤ M * (t + 1) - 1 - i := by
    rw [Nat.mul_succ]
    omega
  calc
    M * T ≤ M * (2 * t) := Nat.mul_le_mul_left M hT
    _ = 2 * (M * t) := Nat.mul_left_comm M 2 t
    _ ≤ _ := Nat.mul_le_mul_left 2 hshift
