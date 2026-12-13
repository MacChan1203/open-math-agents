import OMAReductions.R_mo_412623_R2

-- Credit: @MacChan1203
/-- Minimize values first, choosing an index only after the minimum is known.
Injectivity makes each weak minimum strict at all later indices. -/
theorem OMA.solution : OMA.R_mo_412623_R2.H2 := by
  classical
  intro f inj
  have pick : ∀ b : ℕ, ∃ j, b ≤ j ∧ ∀ t, b ≤ t → f j ≤ f t := by
    intro b
    have existsValue : ∃ v, ∃ t, b ≤ t ∧ f t = v := ⟨f b, b, le_rfl, rfl⟩
    obtain ⟨j, hj, eq⟩ := Nat.find_spec existsValue
    refine ⟨j, hj, ?_⟩
    intro t ht
    rw [eq]
    exact Nat.find_min' existsValue ⟨t, ht, rfl⟩
  let p (b : ℕ) := Classical.choose (pick b)
  have spec (b : ℕ) : b ≤ p b ∧ ∀ t, b ≤ t → f (p b) ≤ f t :=
    Classical.choose_spec (pick b)
  let a : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (p 0) (fun _ j => p (j + 1))
  have inc (i : ℕ) : a i < a (i + 1) := (spec (a i + 1)).1
  refine ⟨a, inc, ?_, fun i t ht => (spec (a i + 1)).2 t ht⟩
  intro i t ht
  apply Nat.lt_of_le_of_ne _ (fun h => Nat.ne_of_lt ht (inj h))
  cases i with
  | zero => exact (spec 0).2 t (Nat.zero_le _)
  | succ i => exact (spec (a i + 1)).2 t (Nat.le_trans (inc i) ht.le)
