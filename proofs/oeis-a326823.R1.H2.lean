import OMAReductions.R_oeis_a326823_R1

-- A326823, H2. Credit: @MacChan1203
-- A displacement is preserved on an odd step within one square band.
-- It is divided by two on a halving step. At the endpoint the displaced
-- state grows to twice the reference value, then halves to that value.

open OMA.S_oeis_a326823

theorem OMA.shiftRootA326823 (x d : ℕ) (h : x.sqrt ^ 2 + d ≤ x) :
    (x - d).sqrt = x.sqrt := by
  rw [Nat.pow_two] at h
  have ha := Nat.sqrt_le (x - d)
  have hb := Nat.lt_succ_sqrt (x - d)
  have hc := Nat.lt_succ_sqrt x
  by_cases hl : (x - d).sqrt < x.sqrt
  · have := Nat.mul_le_mul (Nat.succ_le_of_lt hl) (Nat.succ_le_of_lt hl)
    omega
  · by_cases hu : x.sqrt < (x - d).sqrt
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt hu) (Nat.succ_le_of_lt hu)
      omega
    · omega

theorem OMA.shiftStepA326823 (x d e : ℕ)
    (h : if x % 2 = 0 then d = 2 * e
         else d % 2 = 0 ∧ d = e ∧ x.sqrt ^ 2 + d ≤ x) :
    f (x - d) = f x - e := by
  by_cases he : x % 2 = 0
  · rw [if_pos he] at h
    have hz : (x - d) % 2 = 0 := by omega
    rw [f, if_pos hz, f, if_pos he]
    omega
  · rw [if_neg he] at h
    have hr := OMA.shiftRootA326823 x d h.2.2
    have hz : (x - d) % 2 ≠ 0 := by omega
    rw [f, if_neg hz, f, if_neg he, hr]
    omega

theorem OMA.catchUpA326823 (x d : ℕ) (lo : x.sqrt ^ 2 + d ≤ x)
    (hp : (x - d) % 2 = 1) (hg : x + d = (x.sqrt + 1) ^ 2) :
    f (f (x - d)) = x := by
  have hr := OMA.shiftRootA326823 x d lo
  have ha : f (x - d) = 2 * x := by
    rw [f, if_neg (by omega : (x - d) % 2 ≠ 0), hr, ← hg]
    omega
  rw [ha, f, if_pos (by omega)]
  omega

theorem OMA.solution : OMA.R_oeis_a326823_R1.H2 := by
  intro n k d h
  obtain ⟨_, _, walk, lo, hp, hg⟩ := h
  have track : ∀ j : ℕ, j ≤ k → f^[j] (n - d 0) = f^[j] n - d j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact OMA.shiftStepA326823 _ _ _ (walk j hj)
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', track k (Nat.le_refl k)]
  exact OMA.catchUpA326823 _ _ lo hp hg
