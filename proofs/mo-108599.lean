import OMAStatements.S_mo_108599

/-! Double-count the pairs by coordinate, then identify the filtered pairs by extensionality.
This shortens Aryan-Poonacha's original Left to Solve proof in pull request 82367. -/

open Finset OMA.S_mo_108599

theorem OMA.solution : type_of% @OMA.S_mo_108599.main := by
  intro N K S _ _
  unfold expectedShared shared
  rw [← sum_div]
  congr 1
  conv_lhs => simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_powersetCard]
  congr 2
  ext P
  simp only [mem_filter, mem_powersetCard, subset_iff, imp_and, forall_and]
  tauto
