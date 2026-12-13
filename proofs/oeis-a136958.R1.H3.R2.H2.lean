import OMAReductions.R_oeis_a136958_R1_H3_R2

/-! Prefix sieve. Square intervals for the excluded prefixes force a bad
digit in the hundred-thousands, ten-thousands or thousands position. -/

open OMA.S_oeis_a136958
open OMA.R_oeis_a136958_R1_H3_R2

namespace OMA.Prefix48

lemma digit {x : ℕ} (hx : UsesDigits0478 x) (t : ℕ) :
    x / 10 ^ t % 10 = 0 ∨ x / 10 ^ t % 10 = 4 ∨
    x / 10 ^ t % 10 = 7 ∨ x / 10 ^ t % 10 = 8 := by
  by_cases h : x / 10 ^ t = 0
  · simp [h]
  exact OMA.R_oeis_a136958_R1.uses_last _ (Nat.pos_of_ne_zero h) (parts hx t).2

set_option maxHeartbeats 3000000 in
lemma forbidden_ranges (P Z : ℕ) (hz : UsesDigits0478 Z) (lo : P ^ 2 ≤ Z) (hi : Z < (P + 1) ^ 2) :
    ¬ (400 ≤ P ∧ P < 500) ∧ ¬ (700 ≤ P ∧ P < 810) ∧
    ¬ (844 ≤ P ∧ P < 850) ∧ ¬ (870 ≤ P ∧ P < 877) ∧ P ≠ 884 := by
  have window (l u : ℕ) (h : l ≤ P ∧ P < u) : l * l ≤ Z ∧ Z < u * u := by
    rw [pow_two] at lo hi
    have hk : P + 1 ≤ u := h.2
    exact ⟨(Nat.mul_le_mul h.1 h.1).trans lo, hi.trans_le (Nat.mul_le_mul hk hk)⟩
  have a := digit hz 5
  have b := digit hz 4
  have c := digit hz 3
  norm_num at a b c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have w := window 400 500 h
    omega
  · intro h
    have w := window 700 810 h
    omega
  · intro h
    have w := window 844 850 h
    omega
  · intro h
    have w := window 870 877 h
    omega
  · intro h
    have w := window 884 885 (by omega)
    omega

end OMA.Prefix48

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a136958_R1_H3_R2.H2 := by
  intro P Z hmin hmax hp hz hlo hhi
  have a := OMA.Prefix48.digit hp 2
  have b := OMA.Prefix48.digit hp 1
  have c := OMA.Prefix48.digit hp 0
  norm_num at a b c
  have hn := OMA.Prefix48.forbidden_ranges P Z hz hlo hhi
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega
