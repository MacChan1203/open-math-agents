import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped Classical

private lemma projection_for_finite {α : Type*} (T : Finset α) (u v : α → ℝ)
    (huv : ∀ p q : α, u p = u q → v p = v q → p = q) :
    ∃ a : ℝ, Set.InjOn (fun p => u p + a * v p) (T : Set α) := by
  classical
  let bad := (T ×ˢ T).image (fun z : α × α => (u z.2 - u z.1) / (v z.1 - v z.2))
  obtain ⟨a, ha⟩ := bad.exists_notMem
  refine ⟨a, ?_⟩
  intro p hp q hq he
  change u p + a * v p = u q + a * v q at he
  by_cases h : v p = v q
  · apply huv _ _ _ h
    rw [h] at he
    linarith
  · exfalso
    apply ha
    apply Finset.mem_image.mpr
    refine ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, ?_⟩
    change (u q - u p) / (v p - v q) = a
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linarith only [he, mul_sub a (v p) (v q)]

private lemma scalar_rank_bins {α β : Type*} [LinearOrder β] (T : Finset α)
    (g : α → β) (hg : Set.InjOn g (T : Set α)) (s : ℕ)
    (hs : 8 ≤ s) (hn : 32 * s ≤ T.card) :
    ∃ f : α → ℕ, (∀ p ∈ T, f p < 32 * s) ∧
      (∀ p ∈ T, ∀ q ∈ T, f p < f q → g p < g q) ∧
      4 * s * (∑ i ∈ Finset.range (32 * s), (T.filter (fun p => f p = i)).card ^ 2)
        ≤ T.card ^ 2 := by
  classical
  let S := T.image g
  let e := (S.orderIsoOfFin rfl).symm
  let r : α → ℕ := fun x => if h : g x ∈ S then (e ⟨g x, h⟩).val else 0
  have hr (x) (hx : x ∈ T) : r x = (e ⟨g x, Finset.mem_image_of_mem g hx⟩).val := by
    have hS : g x ∈ S := Finset.mem_image_of_mem g hx
    simp only [r, dif_pos hS]
  let k := 32 * s
  let w := T.card / k + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hw : 0 < w := Nat.succ_pos _
  have hnlt : T.card < k * w := by
    have h₀ : T.card / k < w := Nat.lt_succ_self _
    simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hk).mp h₀
  have hkw : k * w ≤ 2 * T.card := by
    dsimp [w]
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_div_le T.card k
    change k ≤ T.card at hn
    omega
  let f : α → ℕ := fun x => r x / w
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : r p < S.card := by rw [hr p hp]; exact (e _).isLt
    have hS : S.card ≤ T.card := Finset.card_image_le
    exact (Nat.div_lt_iff_lt_mul hw).mpr (lt_trans (lt_of_lt_of_le hp' hS) hnlt)
  · intro p hp q hq hl
    have hrlt : r p < r q := by
      by_contra! hh
      exact hl.not_ge (Nat.div_le_div_right hh)
    rw [hr p hp, hr q hq] at hrlt
    exact (e.lt_iff_lt.mp (show e _ < e _ from hrlt))
  · have hcard (i : ℕ) : (T.filter (fun x => f x = i)).card ≤ w := by
      calc
        _ ≤ (Finset.range w).card := by
          apply Finset.card_le_card_of_injOn (fun x => r x % w)
          · intro x hx
            exact Finset.mem_range.mpr (Nat.mod_lt _ hw)
          · intro p hp q hq heq
            obtain ⟨hpT, hpf⟩ := Finset.mem_filter.mp hp
            obtain ⟨hqT, hqf⟩ := Finset.mem_filter.mp hq
            have hd : r p / w = r q / w := hpf.trans hqf.symm
            have hm : r p % w = r q % w := heq
            have hrr : r p = r q := by
              calc
                r p = w * (r p / w) + r p % w := (Nat.div_add_mod _ _).symm
                _ = w * (r q / w) + r q % w := by rw [hd, hm]
                _ = r q := Nat.div_add_mod _ _
            rw [hr p hpT, hr q hqT] at hrr
            apply hg hpT hqT
            exact congrArg Subtype.val (e.injective (Fin.ext hrr))
        _ = w := Finset.card_range _
    have hsum : (∑ i ∈ Finset.range k, (T.filter (fun p => f p = i)).card ^ 2)
        ≤ k * w ^ 2 := by
      calc
        _ ≤ ∑ _i ∈ Finset.range k, w ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.pow_le_pow_left (hcard i) 2
        _ = _ := by simp
    change 4 * s * (∑ i ∈ Finset.range k, _) ≤ _
    calc
      _ ≤ 4 * s * (k * w ^ 2) := Nat.mul_le_mul_left _ hsum
      _ ≤ T.card ^ 2 := by
        have hh := Nat.pow_le_pow_left hkw 2
        dsimp [k] at hh ⊢
        nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3.H1 := by
  intro s hs
  refine ⟨32 * s, ?_⟩
  intro T hn
  obtain ⟨a, ha⟩ := projection_for_finite T (fun p => p 0) (fun p => p 1) (by
    intro p q h₀ h₁
    apply PiLp.ext
    exact Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)
  exact ⟨a, scalar_rank_bins T _ ha s hs hn⟩
