import OMAReductions.R_oeis_a055177_R1

-- Credit: @MacChan1203
open OMA.S_oeis_a055177

-- Stage 62 is still missing 103 and 186. Use a single common stage for
-- the full interval and check the finite assertion in the kernel.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000000 in
theorem coverage63 : ∀ i : Fin 186, i.val + 1 ∈ stage 63 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a055177_R1.H1 := by
  intro m hm hle
  refine ⟨63, ?_⟩
  have h := coverage63 ⟨m - 1, by omega⟩
  change m - 1 + 1 ∈ stage 63 at h
  rwa [Nat.sub_add_cancel hm] at h
