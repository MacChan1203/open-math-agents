import OMAReductions.R_oeis_a235923_R1

-- Reduction oeis-a235923.R1.H2.R1 of step oeis-a235923.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a235923_R1_H2_R1

open OMA.S_oeis_a235923 Filter
open scoped Classical

/- A sufficient route to a mean of ten. Count hits without testing minimality.
For even bases the final digit of an odd input is odd. For odd bases it
need not be, so a last-digit sieve has different local conditions.
The two exceptional sets may overlap. Neither density estimate is proved here. -/

def H1 : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n,
    if ∃ b : ℕ, 2 ≤ b ∧ b < 10 ∧ b % 2 = 0 ∧
      IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits b (R i)))
    then (1 : ℝ) else 0) / n) atTop (nhds 0)

def H2 : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n,
    if ∃ b : ℕ, 2 ≤ b ∧ b < 10 ∧ b % 2 = 1 ∧
      IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits b (R i)))
    then (1 : ℝ) else 0) / n) atTop (nhds 0)

lemma least_base (i : ℕ) (hi : 1 ≤ i) :
    a i ≤ 10 ∧ 1 < a i ∧
    IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits (a i) (R i))) := by
  let S := {b : ℕ | 1 < b ∧ IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits b (R i)))}
  have h : 10 ∈ S := by
    refine ⟨by decide, i, hi, ?_⟩
    exact (Nat.ofDigits_digits 10 (R i)).symm
  exact ⟨Nat.sInf_le h, Nat.sInf_mem (show S.Nonempty from ⟨10, h⟩)⟩

theorem main : H1 → H2 → OMA.R_oeis_a235923_R1.H2 := by
  intro he ho
  let hit := fun (r i : ℕ) => if ∃ b : ℕ, 2 ≤ b ∧ b < 10 ∧ b % 2 = r ∧
    IsRamanujanPrime (Nat.ofDigits 10 (Nat.digits b (R i))) then (1 : ℝ) else 0
  let freq := fun (r n : ℕ) => (∑ i ∈ Finset.Icc 1 n, hit r i) / n
  have he' : Tendsto (freq 0) atTop (nhds 0) := he
  have ho' : Tendsto (freq 1) atTop (nhds 0) := ho
  have low : Tendsto (fun n => 10 - 8 * (freq 0 n + freq 1 n)) atTop (nhds 10) := by
    have c : Tendsto (fun _ : ℕ => (10 : ℝ)) atTop (nhds 10) := tendsto_const_nhds
    have d : Tendsto (fun _ : ℕ => (8 : ℝ)) atTop (nhds 8) := tendsto_const_nhds
    simpa using c.sub (d.mul (he'.add ho'))
  have bounds : ∀ᶠ n : ℕ in atTop,
      10 - 8 * (freq 0 n + freq 1 n) ≤ (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / n ∧
      (∑ i ∈ Finset.Icc 1 n, (a i : ℝ)) / n ≤ 10 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hc : (∑ _i ∈ Finset.Icc 1 n, (10 : ℝ)) = n * (10 : ℝ) := by
      simp [Nat.card_Icc]
    constructor
    · have hs : (∑ i ∈ Finset.Icc 1 n, (10 - 8 * (hit 0 i + hit 1 i))) ≤
          ∑ i ∈ Finset.Icc 1 n, (a i : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hu, hl, hp⟩ := least_base i (Finset.mem_Icc.mp hi).1
        have hl' : (2 : ℝ) ≤ a i := by exact_mod_cast (show 2 ≤ a i by omega)
        by_cases h : a i = 10
        · rw [h]
          unfold hit
          split_ifs <;> norm_num
        · have hx : hit (a i % 2) i = 1 := by
            unfold hit
            exact if_pos ⟨a i, by omega, by omega, rfl, hp⟩
          have hnz (r : ℕ) : 0 ≤ hit r i := by unfold hit; split <;> norm_num
          rcases (show a i % 2 = 0 ∨ a i % 2 = 1 by omega) with h0 | h1
          · rw [h0] at hx
            linarith [hnz 1]
          · rw [h1] at hx
            linarith [hnz 0]
      rw [Finset.sum_sub_distrib, hc, ← Finset.mul_sum, Finset.sum_add_distrib] at hs
      unfold freq
      rw [← add_div, ← mul_div_assoc, le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', mul_comm (10 : ℝ)]
      exact hs
    · apply (div_le_iff₀ hn').2
      rw [mul_comm, ← hc]
      apply Finset.sum_le_sum
      intro i hi
      exact_mod_cast (least_base i (Finset.mem_Icc.mp hi).1).1
  exact ⟨10, tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)⟩

end OMA.R_oeis_a235923_R1_H2_R1
