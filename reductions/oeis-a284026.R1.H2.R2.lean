import OMAReductions.R_oeis_a284026_R1

/-!
# A single excluded pair on the ninth diagonal suffices for the Rule 782 axis
Credit: @MacChan1203
Source: https://oeis.org/A284026

Use the axis bounds, symmetry and checkerboard identity in the imported
reduction. The inner pattern is inspired by the construction for the sister
sequence A284027. Instead of fixing two cells on the tenth diagonal for
all even generations, we allow either of two sites on the ninth diagonal
to light up, provided they do not light up together at odd generations.

The distinction matters at (5,3). Its two inward neighbors are on, so the
only way to activate it is to have both outer neighbors on. The converse
below shows the exclusion is necessary for persistence of this patch.
-/

namespace OMA.R_oeis_a284026_R1_H2_R2

open OMA.S_oeis_a284026 OMA.R_oeis_a284026_R1.Rule782

/-- Three early support values and the state at the start of the invariant. -/
def H1 : Prop :=
  cell 782 23 2 1 = true ∧ cell 782 25 2 1 = true ∧ cell 782 27 2 1 = true ∧
  cell 782 28 2 1 = true ∧
  cell 782 28 2 2 = false ∧
  cell 782 28 3 1 = false ∧
  cell 782 28 3 2 = false ∧
  cell 782 28 3 3 = false ∧
  cell 782 28 4 1 = true ∧
  cell 782 28 4 2 = false ∧
  cell 782 28 4 3 = true ∧
  cell 782 28 5 1 = false ∧
  cell 782 28 5 2 = true ∧
  cell 782 28 5 3 = false

/-- Exclude just one joint state at odd times, with no fixed value for either site. -/
def H2 : Prop :=
  ∀ t : ℕ, 29 ≤ t → t % 2 = 1 → cell 782 t 6 3 = false ∨ cell 782 t 5 4 = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R1.H2.R2.lean (via LTS Wiki)
-- The patch below uses only eleven cells, with the axis bounds supplied separately.
lemma persistent (start : H1) (outer : H2) (t : ℕ) (ht : 28 ≤ t) :
    cell 782 t 2 1 = true ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 5 1 = false ∧
      cell 782 t 5 2 = true ∧
      cell 782 t 5 3 = false := by
  induction t, ht using Nat.le_induction with
  | base => exact start.2.2.2
  | succ t ht ih =>
    obtain ⟨s21, s22, s31, s32, s33, s41, s42, s43, s51, s52, s53⟩ := ih
    have a20 := (safeAxis t (by omega)).2
    have mid := (good safeAxis t (by omega)).2
    have a30 : cell 782 t 3 0 = false := mid 3 (by decide) (by omega)
    have a40 : cell 782 t 4 0 = false := mid 4 (by decide) (by omega)
    have a50 : cell 782 t 5 0 = false := mid 5 (by decide) (by omega)
    have s12 := cell_swap t 2 1
    have s23 := cell_swap t 3 2
    have s34 := cell_swap t 4 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cell_succ]
      norm_num only
      rw [s21, s31, s22, a20]
      cases cell 782 t 1 1 <;> rfl
    · rw [cell_succ]
      norm_num only
      rw [s22, s32, s12, s23, s21, s32]
      rfl
    · rw [cell_succ]
      norm_num only
      rw [s31, s41, s21, s32, a30]
      rfl
    · rw [cell_succ]
      norm_num only
      rw [s32, s42, s22, s33, s31]
      rfl
    · rw [cell_succ]
      norm_num only
      rw [s33, s43, s23, s34, s32, s43]
      rfl
    · rw [cell_succ]
      norm_num only
      rw [s41, s51, s31, s42, a40]
      rfl
    · rw [cell_succ]
      norm_num only
      rw [s42, s52, s32, s43, s41]
      rfl
    · rw [cell_succ]
      norm_num only
      rw [s43, s53, s33, s42]
      cases cell 782 t 4 4 <;> rfl
    · rw [cell_succ]
      norm_num only
      rw [s51, s41, s52, a50]
      cases cell 782 t 6 1 <;> rfl
    · rw [cell_succ]
      norm_num only
      rw [s52, s42, s53, s51]
      cases cell 782 t 6 2 <;> rfl
    · by_cases odd : t % 2 = 1
      · rw [cell_succ]
        norm_num only
        rw [s53, s43, s52]
        rcases outer t (by omega) odd with h | h
        · rw [h]
          cases cell 782 t 5 4 <;> rfl
        · rw [h]
          cases cell 782 t 6 3 <;> rfl
      · rw [Rule782Core.paired t 5 3 (by omega), s53]

/-- Simultaneous activation is exactly what breaks the last entry of the patch. -/
lemma necessary (keep : ∀ t : ℕ, 28 ≤ t →
    cell 782 t 4 3 = true ∧ cell 782 t 5 2 = true ∧ cell 782 t 5 3 = false) : H2 := by
  intro t ht _
  obtain ⟨a, b, c⟩ := keep t (by omega)
  have d := (keep (t+1) (by omega)).2.2
  rw [cell_succ] at d
  norm_num only at d
  rw [c, a, b] at d
  cases e : cell 782 t 6 3
  · exact Or.inl rfl
  cases f : cell 782 t 5 4
  · exact Or.inr rfl
  rw [e, f] at d
  exact absurd d (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284026.R1.H2.R1.lean (via LTS Wiki)
-- Two active neighbors switch off (1,1), then the origin is the sole active neighbor.
lemma fire (t : ℕ) (ht : 22 ≤ t) (support : cell 782 t 2 1 = true)
    (quiet : cell 782 t 1 0 = false) : cell 782 (t+2) 1 0 = true := by
  have off : cell 782 (t+1) 1 1 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 1 0, cell_swap t 2 1, support, quiet]
    cases cell 782 t 1 1 <;> rfl
  have h := safeAxis (t+1) (by omega)
  rw [show t+2 = (t+1)+1 by rfl, cell_succ]
  norm_num only
  rw [cell_neg_j (t+1) 1 1, off, h.1, h.2]
  cases cell 782 (t+1) 1 0 <;> rfl

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1.H2 := by
  intro start outer t ht odd quiet
  refine fire t ht ?_ quiet
  by_cases late : 28 ≤ t
  · exact (persistent start outer t late).1
  rcases (show t = 23 ∨ t = 25 ∨ t = 27 by omega) with h | h | h
  · exact h.symm ▸ start.1
  · exact h.symm ▸ start.2.1
  · exact h.symm ▸ start.2.2.1

end OMA.R_oeis_a284026_R1_H2_R2
