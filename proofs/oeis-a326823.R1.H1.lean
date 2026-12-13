import OMAReductions.R_oeis_a326823_R1

-- A326823, H1. Credit: @MacChan1203
-- Square gap descent as suggested in note 955827 by @PianothShaveck.
-- Keep the original lower bound fixed and induct on the distance to the top.

open OMA.S_oeis_a326823

theorem OMA.bandRootA326823 (x r : ℕ) (lo : r * r ≤ x)
    (hi : x < (r + 1) ^ 2) : x.sqrt = r := by
  rw [Nat.pow_two] at hi
  have a := Nat.sqrt_le x
  have b := Nat.lt_succ_sqrt x
  by_cases h : x.sqrt < r
  · have := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    omega
  · by_cases h' : r < x.sqrt
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt h') (Nat.succ_le_of_lt h')
      exact False.elim ((Nat.not_le_of_lt hi) (Nat.le_trans this a))
    · omega

theorem OMA.squareGapA326823 (n r : ℕ) (hn : 5 ≤ n) (lo : r * r ≤ n) :
    (r + 1) ^ 2 ≤ 2 * n := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  by_cases h : 3 ≤ r
  · have := Nat.mul_le_mul_right r h
    omega
  · have : r * r ≤ 2 * 2 :=
      Nat.mul_le_mul (by omega : r ≤ 2) (by omega : r ≤ 2)
    omega

theorem OMA.consumeGapA326823 (n r : ℕ) (lo : r * r ≤ n) (hn : 5 ≤ n)
    (hp : r % 2 = 0) (g x : ℕ) (hx : n ≤ x) (hu : x < (r + 1) ^ 2)
    (hg : (r + 1) ^ 2 - x = g) : ∃ i : ℕ, 0 < f^[i] x ∧ f^[i] x < n := by
  induction g using Nat.strongRecOn generalizing x with
  | ind g ih =>
    by_cases he : x % 2 = 0
    · have hs := OMA.squareGapA326823 n r hn lo
      refine ⟨1, ?_⟩
      change 0 < f x ∧ f x < n
      rw [f, if_pos he]
      omega
    · have hr := OMA.bandRootA326823 x r (Nat.le_trans lo hx) hu
      have odd : (r + 1) ^ 2 % 2 = 1 := by
        rw [Nat.pow_two, Nat.mul_mod, show (r + 1) % 2 = 1 by omega]
      have ha : f x = x + (r + 1) ^ 2 := by rw [f, if_neg he, hr]
      have hb : f (f x) = (x + (r + 1) ^ 2) / 2 := by
        rw [ha, f, if_pos (by omega)]
      have hl : x < f (f x) := by omega
      have hh : f (f x) < (r + 1) ^ 2 := by omega
      obtain ⟨i, hi⟩ := ih ((r + 1) ^ 2 - f (f x)) (by omega)
        (f (f x)) (by omega) hh rfl
      exact ⟨i + 2, hi⟩

theorem OMA.solution : OMA.R_oeis_a326823_R1.H1 := by
  intro n hn hp
  have hu : n < (n.sqrt + 1) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.lt_succ_sqrt n
  exact OMA.consumeGapA326823 n n.sqrt (Nat.sqrt_le n) hn hp _ n
    (Nat.le_refl n) hu rfl
