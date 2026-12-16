import OMAReductions.R_oeis_a237612_R1

-- Reduction oeis-a237612.R1.H2.R1 of step oeis-a237612.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a237612_R1_H2_R1

open OMA.S_oeis_a237612

private theorem hit (n a b : ℕ) (hn : 0 < n) (ha : 0 < a)
    (h : (a - 1) % n + (b - a) ≥ n) :
    ∃ k : ℕ, 0 < k ∧ a ≤ k * n ∧ k * n < b := by
  refine ⟨(a - 1) / n + 1, by omega, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((a - 1) / n) n]
  have hd := Nat.mod_add_div (a - 1) n
  have hr := Nat.mod_lt (a - 1) hn
  omega

private theorem plateau (m x : ℕ) (hm : 0 < m)
    (hl : pr m ≤ x) (hu : x < Nat.nth Nat.Prime m) :
    Nat.primeCounting x = m := by
  unfold pr at hl
  have lo := Nat.monotone_primeCounting hl
  have hi := Nat.monotone_primeCounting' (show x + 1 ≤ Nat.nth Nat.Prime m from hu)
  rw [Nat.primeCounting'_nth_eq] at hi
  have he : Nat.primeCounting (Nat.nth Nat.Prime (m - 1)) = m - 1 + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (m - 1)
  rw [he] at lo
  change Nat.primeCounting x ≤ m at hi
  omega

/-- An envelope for the right endpoints. The ratio 2/3 leaves slack
since the expected asymptotic ratio at the endpoint is 8/9. -/
def H1 : Prop := ∀ n s : ℕ, 1000 < n → 0 < s → 3 * s ≤ 2 * n →
  Nat.nth Nat.Prime (s * s) ≤ pr n * n

/-- A wrap of the residue in a gap at a square index. Subtracting one
from the left endpoint allows a multiple exactly at that endpoint. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ s : ℕ, 0 < s ∧ 3 * s ≤ 2 * n ∧
  (pr (s * s) - 1) % n + (Nat.nth Nat.Prime (s * s) - pr (s * s)) ≥ n

theorem main : H1 → H2 → OMA.R_oeis_a237612_R1.H2 := by
  intro bound wrap n hn
  obtain ⟨s, hs, hsize, hgap⟩ := wrap n hn
  have ha : 0 < pr (s * s) := (Nat.prime_nth_prime (s * s - 1)).pos
  obtain ⟨k, hk, hl, hu⟩ := hit n (pr (s * s)) (Nat.nth Nat.Prime (s * s))
    (by omega) ha hgap
  refine ⟨k, hk, ?_, s, plateau (s * s) (k * n) (Nat.mul_pos hs hs) hl hu⟩
  exact lt_of_not_ge fun h =>
    (not_lt_of_ge (le_trans (bound n s hn hs hsize) (Nat.mul_le_mul_right n h))) hu

end OMA.R_oeis_a237612_R1_H2_R1
