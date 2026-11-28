import OMAStatements.S_oeis_a215944
import Mathlib.Tactic.IntervalCases

open OMA.S_oeis_a215944

namespace OMA

lemma noComanForm : ¬hasComanForm 3048841 := by
  rintro ⟨p, m, n, h⟩
  cases p with
  | zero => simp at h
  | succ q =>
    have ha : (m + 1) * (q + 1) - m = q * m + (q + 1) := by
      rw [Nat.mul_comm (m + 1) (q + 1)]
      simp [Nat.add_mul, Nat.mul_add]
      omega
    have hb : (n + 1) * (q + 1) - n = q * n + (q + 1) := by
      rw [Nat.mul_comm (n + 1) (q + 1)]
      simp [Nat.add_mul, Nat.mul_add]
      omega
    rw [ha, hb] at h
    have hbound : (q+1) * (q+1) * (q+1) ≤ 3048841 := by
      rw [h]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hq : q + 1 < 146 := by
      by_contra! hbad
      have := Nat.mul_le_mul (Nat.mul_le_mul hbad hbad) hbad
      omega
    have hd : q + 1 ∣ 3048841 := ⟨(q*m+(q+1)) * (q*n+(q+1)), by simpa [Nat.mul_assoc] using h⟩
    have small : ∀ j : Fin 146, j.val ∣ 3048841 → j.val = 1 ∨ j.val = 61 := by decide
    rcases small ⟨q+1, hq⟩ hd with h1 | h61
    · change q + 1 = 1 at h1
      have : q = 0 := by omega
      simp [this] at h
    · change q + 1 = 61 at h61
      have : q = 60 := by omega
      subst q
      have hm : m ≤ 13 := by
        have hl := Nat.mul_le_mul_left (61*(60*m+61)) (show 61 ≤ 60*n+61 by omega)
        change 3048841 = 61 * (60*m+61) * (60*n+61) at h
        omega
      interval_cases m <;> omega

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215944.main) := by
  intro h
  have hN : Nat.FermatPsp 3048841 2 :=
    ⟨dvd_trans (by decide : 3048841 ∣ 2^60 - 1)
        (Nat.pow_sub_one_dvd_pow_sub_one 2 (by decide : 60 ∣ 3048841 - 1)),
      Nat.not_prime_of_mul_eq (by decide : 61*49981 = 3048841) (by decide) (by decide), by decide⟩
  have hd : Nat.FermatPsp 49981 2 :=
    ⟨dvd_trans (by decide : 49981 ∣ 2^30 - 1)
        (Nat.pow_sub_one_dvd_pow_sub_one 2 (by decide : 30 ∣ 49981 - 1)),
      Nat.not_prime_of_mul_eq (by decide : 151*331 = 49981) (by decide) (by decide), by decide⟩
  obtain ⟨k, hk⟩ := h 3048841 hN ⟨49981, by decide, by decide, hd⟩ OMA.noComanForm
  omega
