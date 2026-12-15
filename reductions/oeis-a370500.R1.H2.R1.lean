import OMAReductions.R_oeis_a370500_R1

-- Reduction of the finite fixed point check for A370500.
-- Credit: @MacChan1203

namespace OMA.R_oeis_a370500_R1_H2_R1

open OMA.S_oeis_a370500

-- The public sequence reads an older entry from a longer reversed list.
-- Relate that convention to the newest entry of the shorter prefix.
def H1 : Prop :=
  a 1 = 1 ∧ ∀ k : ℕ, a (k + 2) = (terms k).headD 0

-- A finite trace certificate. Only smaller candidates need to be ruled out.
-- The trace starts at index two, so the last prefix has index 3996.
def H2 : Prop :=
  ∃ t : ℕ → List ℕ, t 0 = [2, 1] ∧
    (∀ k : ℕ, k < 3996 →
      let ok := fun m : ℕ => 0 < m ∧ m ∉ t k ∧ Nat.Coprime m ((t k).headD 0) ∧
        ¬ Nat.Coprime (sopfr m) (sopfr ((t k).headD 0))
      ∃ v : ℕ, t (k + 1) = v :: t k ∧ ok v ∧ ∀ m : ℕ, m < v → ¬ ok m) ∧
    (∀ k : ℕ, k ≤ 3996 → ((t k).headD 0 = k + 2 ↔
      k + 2 ∈ ({2, 4, 56, 72, 138, 200, 438, 500, 540, 590, 3998} : Set ℕ)))

theorem main : H1 → H2 → OMA.R_oeis_a370500_R1.H2 := by
  rintro ⟨hone, hread⟩ ⟨t, hzero, hstep, hfixed⟩
  have trace_eq : ∀ k : ℕ, k ≤ 3996 → terms k = t k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [terms, hzero]
    | succ k ih =>
      intro hk
      obtain ⟨v, hv, good, smaller⟩ := hstep k (by omega)
      have least : IsLeast {m : ℕ | 0 < m ∧ m ∉ t k ∧ Nat.Coprime m ((t k).headD 0) ∧
          ¬ Nat.Coprime (sopfr m) (sopfr ((t k).headD 0))} v := by
        refine ⟨good, ?_⟩
        intro m hm
        exact le_of_not_gt fun h => smaller m h hm
      have heq : OMA.S_oeis_a370500.next (t k) = v := least.csInf_eq
      rw [terms, ih (by omega), heq, hv]
  unfold OMA.R_oeis_a370500_R1.H2
  ext n
  change (1 ≤ n ∧ n ≤ 3998 ∧ a n = n) ↔ _
  rcases n with _ | n
  · norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases n with _ | k
  · norm_num [hone, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hk : k ≤ 3996
  · rw [hread k, trace_eq k hk, hfixed k hk]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end OMA.R_oeis_a370500_R1_H2_R1
