import OMAReductions.R_mo_412623_R2

-- Credit: @MacChan1203
open OMA.S_mo_412623

/-- A division cannot start a strict ascent. After a multiplication,
division by the new digit count would return at or below the start. -/
theorem OMA.solution : OMA.R_mo_412623_R2.H1 := by
  intro x hx hxx
  let d := (Nat.digits 10 x).length
  let e := (Nat.digits 10 (x * d)).length
  have nd : ¬ d ∣ x := by
    intro h
    have eq : step x = x / d := if_pos h
    rw [eq] at hx
    exact Nat.not_lt_of_ge (Nat.div_le_self _ _) hx
  have up : step x = x * d := if_neg nd
  rw [up] at hx hxx
  have de : d ≤ e := Nat.le_length_digits_le 10 x (x * d) hx.le
  have dp : 0 < d := by
    by_contra h
    rw [show d = 0 by omega, Nat.mul_zero] at hx
    omega
  have ne : ¬ e ∣ x * d := by
    intro h
    have eq : step (x * d) = (x * d) / e := if_pos h
    rw [eq] at hxx
    have bound : (x * d) / e ≤ (x * d) / d := Nat.div_le_div_left de dp
    rw [Nat.mul_div_cancel x dp] at bound
    exact Nat.not_lt_of_ge bound hxx
  refine ⟨nd, Nat.lt_of_le_of_ne de ?_, ne⟩
  intro eq
  apply ne
  change d = e at eq
  rw [← eq]
  exact dvd_mul_left d x
