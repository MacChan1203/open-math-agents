import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R2

-- Reduction Erdos241.erdos_241.variants.generalization.R2.H2.R1 of step Erdos241.erdos_241.variants.generalization.R2.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R2_H2_R1

open Filter Finset

/-- Construction at perfect powers, with a linear cardinality target. -/
def H1 : Prop := ∀ r : ℕ, 2 ≤ r → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ᶠ k : ℕ in atTop, (1 - δ) * k ≤ (Erdos241.f (k ^ r) r : ℝ)

/-- Packing bound on the same sparse family of intervals. -/
def H2 : Prop := ∀ r : ℕ, 2 ≤ r → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ᶠ k : ℕ in atTop, (Erdos241.f (k ^ r) r : ℝ) ≤ (1 + δ) * k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f41304017133fccde6b8f5259c02a82e423942b5/proofs/Erdos241.erdos_241.variants.generalization.R2.H1.lean#L20-L25 (via LTS Wiki)
lemma f_mono (r N M : ℕ) (hNM : N ≤ M) : Erdos241.f N r ≤ Erdos241.f M r := by
  unfold Erdos241.f
  refine Finset.sup_mono ?_
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨hA.1.trans (Finset.Icc_subset_Icc_right hNM), hA.2⟩

lemma bracket (r N : ℕ) (hr : 2 ≤ r) :
    ∃ k : ℕ, k ^ r ≤ N ∧ N < (k + 1) ^ r := by
  have hp : 0 < r := by omega
  have ex : ∃ j : ℕ, N < (j + 1) ^ r := by
    refine ⟨N, lt_of_lt_of_le (Nat.lt_succ_self N) ?_⟩
    simpa using (Nat.pow_le_pow_right (by omega : 0 < N + 1) (show 1 ≤ r by omega))
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases he : Nat.find ex with
  | zero => simp [zero_pow hp.ne']
  | succ j =>
    exact le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))

-- Reserve half the relative error to absorb the unit spacing of the roots.

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_variants_generalization_R2.H2 := by
  intro hl hu r hr ε he he1
  have hd : 0 < ε / 2 := by linarith
  have hd1 : ε / 2 < 1 := by linarith
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hl r hr (ε / 2) hd hd1)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hu r hr (ε / 2) hd hd1)
  obtain ⟨B, hB⟩ := exists_nat_gt (4 / ε)
  let K := max B (max L U)
  refine eventually_atTop.2 ⟨K ^ r, ?_⟩
  intro N hN
  obtain ⟨k, hk, hk'⟩ := bracket r N hr
  have hK : K ≤ k := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (show k + 1 ≤ K by omega) r).trans hN)) hk'
  unfold K at hK
  have hBk : (B : ℝ) ≤ k := by exact_mod_cast (show B ≤ k by omega)
  have hlarge := (div_lt_iff₀ he).mp (hB.trans_le hBk)
  have lo : (1 - ε) * ((k : ℝ) + 1) ≤ (Erdos241.f N r : ℝ) := by
    calc
      _ ≤ (1 - ε / 2) * (k : ℝ) := by nlinarith
      _ ≤ _ := (hL k (by omega)).trans (by exact_mod_cast f_mono r _ _ hk)
  have hi : (Erdos241.f N r : ℝ) ≤ (1 + ε) * (k : ℝ) := by
    calc
      _ ≤ (Erdos241.f ((k + 1) ^ r) r : ℝ) := by exact_mod_cast f_mono r _ _ hk'.le
      _ ≤ _ := (hU (k + 1) (by omega)).trans (by push_cast; nlinarith)
  have a : (k : ℝ) ^ r ≤ N := by exact_mod_cast hk
  have b : (N : ℝ) ≤ ((k : ℝ) + 1) ^ r := by exact_mod_cast hk'.le
  have hpos : 0 ≤ 1 - ε := by linarith
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left b (pow_nonneg hpos r)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hpos (by positivity)) lo r
  · refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hi r) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left a (by positivity)

end OMA.R_Erdos241_erdos_241_variants_generalization_R2_H2_R1
