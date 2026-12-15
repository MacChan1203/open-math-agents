import OMAReductions.R_oeis_a078611_R1

-- Reduction oeis-a078611.R1.H2.R1 of step oeis-a078611.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a078611_R1_H2_R1

-- Count each pair once, using its positive radius. The cutoff separates
-- a binary prime-power correlation from the contribution of higher powers.
open scoped Classical in
def H1 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime →
    2 * Nat.sqrt p < 3 * ((Finset.Ico 1 p).filter fun k =>
      IsPrimePow (p - k) ∧ IsPrimePow (p + k)).card

open scoped Classical in
def H2 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime →
    3 * ((Finset.Ico 1 p).filter fun k =>
      IsPrimePow (p - k) ∧ IsPrimePow (p + k) ∧
      (¬ (p - k).Prime ∨ ¬ (p + k).Prime)).card ≤ 2 * Nat.sqrt p

theorem main : H1 → H2 → OMA.R_oeis_a078611_R1.H2 := by
  classical
  intro lower upper p hp hprime
  have gap := lower p hp hprime
  have strict := lt_of_le_of_lt (upper p hp hprime) gap
  by_contra h
  refine (not_lt_of_ge ?_) strict
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hi, hl, hr⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hi, hl, hr, ?_⟩
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hi
  by_cases left : (p - k).Prime
  · exact Or.inr (fun right => h ⟨k, hk₁, hk₂, left, right⟩)
  · exact Or.inl left

end OMA.R_oeis_a078611_R1_H2_R1
