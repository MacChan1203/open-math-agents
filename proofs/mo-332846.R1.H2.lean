import OMAReductions.R_mo_332846_R1

-- The boundary has no incoming differential. In degree k + 1 the
-- adjacent degrees are k and k + 2.
-- Adapted from the private windows lemma by bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-332846.R1.lean
theorem OMA.solution : OMA.R_mo_332846_R1.H2 := by
  unfold OMA.R_mo_332846_R1.H2
  intro n
  cases n with
  | zero =>
    left
    exact ⟨rfl, by simp, by simp⟩
  | succ k =>
    right
    exact ⟨k, rfl, by simp, by simp⟩
