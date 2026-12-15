import OMAReductions.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1

-- Reduction wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid.R1.H2.R1.H2.R1 of step wp-ulam-s-packing-conjecture-about-the-identity-of-the-worst-packing-convex-solid.R1.H2.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1

open OMA.S_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid
open MeasureTheory

/- Reduce the shape search to countably many finite rational vertex lists.
H1 is the packing problem on these polytopes. H2 is a geometric approximation
estimate, independent of the sphere benchmark. It asks only about finite
observation windows, with the threshold radius allowed to depend on the packing.
One route to H2 is to sandwich K and its outer polytope between nearby dilates
and count the copies meeting the observation ball using disjoint interiors. -/

def H1 : Prop :=
  ∀ V : Finset E, (∀ v ∈ V, ∀ i : Fin 3, ∃ q : ℚ, v i = (q : ℝ)) →
    let P := convexHull ℝ (V : Set E)
    (0 : E) ∈ interior P →
    ¬ (∃ c : E, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P) →
    ∀ ε : ℝ, 0 < ε → ∃ φ : ℕ → E ≃ᵢ E, IsPacking P φ ∧
      packingDensity (Metric.closedBall (0 : E) 1) ≤ upperDensity (⋃ i, φ i '' P) + ε

def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    ¬ (∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) →
    ∀ ε : ℝ, 0 < ε → ∃ V : Finset E,
      (∀ v ∈ V, ∀ i : Fin 3, ∃ q : ℚ, v i = (q : ℝ)) ∧
      let P := convexHull ℝ (V : Set E)
      K ⊆ P ∧ (¬ (∃ c : E, ∀ x ∈ P, (2 : ℝ) • c - x ∈ P)) ∧
      ∀ φ : ℕ → E ≃ᵢ E, IsPacking P φ →
        ∀ᶠ R : ℝ in Filter.atTop,
          (volume ((⋃ i, φ i '' P) ∩ Metric.ball 0 R)).toReal /
            (volume (Metric.ball (0 : E) R)).toReal ≤
          (volume ((⋃ i, φ i '' K) ∩ Metric.ball 0 R)).toReal /
            (volume (Metric.ball (0 : E) R)).toReal + ε

-- Adapted from LTS Wiki declarations 2557092 and 2557093 on the tiling branch.
lemma window_le_one (A : Set E) (R : ℝ) :
    (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ≤ 1 := by
  have hz : 0 ≤ (volume (Metric.ball (0 : E) R)).toReal := ENNReal.toReal_nonneg
  rcases hz.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · rw [div_le_one h]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)

lemma density_cut (A : Set E) (a : ℝ) (ha : upperDensity A < a) :
    ∀ᶠ R : ℝ in Filter.atTop, (volume (A ∩ Metric.ball 0 R)).toReal /
      (volume (Metric.ball (0 : E) R)).toReal ≤ a := by
  rw [upperDensity, Filter.limsup_eq] at ha
  have hne : Set.Nonempty {b : ℝ | ∀ᶠ R : ℝ in Filter.atTop,
      (volume (A ∩ Metric.ball 0 R)).toReal / (volume (Metric.ball (0 : E) R)).toReal ≤ b} :=
    ⟨1, Filter.Eventually.of_forall (window_le_one A)⟩
  by_contra hn
  apply (not_le.mpr ha)
  apply le_csInf hne
  intro b hb
  rw [Set.mem_ofPred_eq] at hb
  exact le_of_not_gt fun hba => hn (hb.mono fun _ h => h.trans hba.le)

lemma density_bound (A : Set E) (a : ℝ)
    (ha : ∀ᶠ R : ℝ in Filter.atTop, (volume (A ∩ Metric.ball 0 R)).toReal /
      (volume (Metric.ball (0 : E) R)).toReal ≤ a) : upperDensity A ≤ a := by
  rw [upperDensity, Filter.limsup_eq]
  refine csInf_le ⟨0, ?_⟩ ha
  intro b hb
  rw [Set.mem_ofPred_eq, Filter.eventually_atTop] at hb
  obtain ⟨R, hR⟩ := hb
  exact le_trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hR R le_rfl)

theorem main : H1 → H2 → OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1.H2 := by
  intro hpoly happrox K hc hv h0 hasym _hnt
  by_contra! hgap
  let ε := (packingDensity (Metric.closedBall (0 : E) 1) - packingDensity K) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
  obtain ⟨V, hq, hsub, hns, hloss⟩ := happrox K hc hv h0 hasym ε he
  let P := convexHull ℝ (V : Set E)
  obtain ⟨φ, hp, hnear⟩ := hpoly V hq (interior_mono hsub h0) hns ε he
  have hk : IsPacking K φ := by
    intro i j hij
    exact (hp i j hij).mono (interior_mono (Set.image_mono hsub))
      (interior_mono (Set.image_mono hsub))
  have hb : BddAbove {d | ∃ ψ : ℕ → E ≃ᵢ E, IsPacking K ψ ∧
      d = upperDensity (⋃ i, ψ i '' K)} := by
    refine ⟨1, ?_⟩
    rintro d ⟨ψ, _, rfl⟩
    exact density_bound _ _ (Filter.Eventually.of_forall (window_le_one _))
  have hd : upperDensity (⋃ i, φ i '' K) ≤ packingDensity K :=
    le_csSup hb ⟨φ, hk, rfl⟩
  have hcut := density_cut (⋃ i, φ i '' K) (packingDensity K + ε)
    (lt_of_le_of_lt hd (lt_add_of_pos_right _ he))
  have hu : upperDensity (⋃ i, φ i '' P) ≤ packingDensity K + ε + ε := by
    apply density_bound
    exact ((hloss φ hp).and hcut).mono fun _ h => h.1.trans (add_le_add h.2 (le_refl ε))
  change packingDensity (Metric.closedBall (0 : E) 1) ≤ upperDensity (⋃ i, φ i '' P) + ε at hnear
  dsimp only [ε] at hu hnear
  linarith only [hu, hnear, hgap]

end OMA.R_wp_ulam_s_packing_conjecture_about_the_identity_of_the_worst_packing_convex_solid_R1_H2_R1_H2_R1
