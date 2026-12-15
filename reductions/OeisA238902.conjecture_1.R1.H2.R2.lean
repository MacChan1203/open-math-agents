import OMAReductions.R_OeisA238902_conjecture_1_R1

-- Reduction OeisA238902.conjecture_1.R1.H2.R2 of step OeisA238902.conjecture_1.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_OeisA238902_conjecture_1_R1_H2_R2

open scoped Classical

-- S indexes maximal runs (a,b] of square values in [1,n²].
-- The mass estimate does not involve residues or sampling.
def H1 : Prop := ∀ n : ℕ, 200000 < n →
  let good := fun t : ℕ =>
    let m := Nat.primeCounting (Nat.primeCounting t)
    m.sqrt ^ 2 = m
  let S := ((Finset.range (n*n+1)) ×ˢ (Finset.range (n*n+1))).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.1 = 0 ∨ ¬ good p.1) ∧
      (p.2 = n*n ∨ ¬ good (p.2+1)) ∧ ∀ t : ℕ, p.1 < t → t ≤ p.2 → good t)
  n * Nat.log 2 n ≤ ∑ p ∈ S, (p.2 - p.1)

-- Upper bound on the signed endpoint discrepancy, written without integer casts.
def H2 : Prop := ∀ n : ℕ, 200000 < n →
  let good := fun t : ℕ =>
    let m := Nat.primeCounting (Nat.primeCounting t)
    m.sqrt ^ 2 = m
  let S := ((Finset.range (n*n+1)) ×ˢ (Finset.range (n*n+1))).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.1 = 0 ∨ ¬ good p.1) ∧
      (p.2 = n*n ∨ ¬ good (p.2+1)) ∧ ∀ t : ℕ, p.1 < t → t ≤ p.2 → good t)
  (∑ p ∈ S, p.2 % n) < n * Nat.log 2 n + ∑ p ∈ S, p.1 % n

lemma missed_run (n a b : ℕ) (hn : 0 < n) (hab : a < b) (hb : b ≤ n*n)
    (miss : ∀ k : ℕ, 1 ≤ k → k ≤ n → a < k*n → k*n ≤ b → False) :
    b - a + a % n = b % n := by
  have hle : b / n * n ≤ b := Nat.div_mul_le_self b n
  have hq : b / n ≤ n := Nat.le_of_mul_le_mul_right (hle.trans hb) hn
  have ha : b / n * n ≤ a := by
    by_contra h
    have hp : 0 < b / n := by
      by_contra hz
      have he : b / n = 0 := by omega
      rw [he, Nat.zero_mul] at h
      omega
    exact miss (b / n) hp hq (by omega) hle
  have he : b / n = a / n :=
    le_antisymm ((Nat.le_div_iff_mul_le hn).mpr ha)
      ((Nat.le_div_iff_mul_le hn).mpr ((Nat.div_mul_le_self a n).trans hab.le))
  have hx := Nat.mod_add_div b n
  have hy := Nat.mod_add_div a n
  rw [he] at hx
  omega

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_1_R1.H2 := by
  intro mass disc n hn
  let good := fun t : ℕ =>
    let m := Nat.primeCounting (Nat.primeCounting t)
    m.sqrt ^ 2 = m
  let S := ((Finset.range (n*n+1)) ×ˢ (Finset.range (n*n+1))).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.1 = 0 ∨ ¬ good p.1) ∧
      (p.2 = n*n ∨ ¬ good (p.2+1)) ∧ ∀ t : ℕ, p.1 < t → t ≤ p.2 → good t)
  have hm : n * Nat.log 2 n ≤ ∑ p ∈ S, (p.2 - p.1) := mass n hn
  have hd : (∑ p ∈ S, p.2 % n) < n * Nat.log 2 n + ∑ p ∈ S, p.1 % n := disc n hn
  by_contra h
  have he : (∑ p ∈ S, (p.2 - p.1)) + (∑ p ∈ S, p.1 % n) = ∑ p ∈ S, p.2 % n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨hr, hab, _, _, hg⟩ := Finset.mem_filter.mp hp
    have hb := Finset.mem_range.mp (Finset.mem_product.mp hr).2
    apply missed_run n p.1 p.2 (by omega) hab (by omega)
    intro k hk hkn ha hkb
    apply h
    unfold OeisA238902.a
    exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk, hkn⟩, hg (k*n) ha hkb⟩⟩
  rw [← he] at hd
  exact (Nat.not_lt_of_ge (Nat.add_le_add_right hm _)) hd

end OMA.R_OeisA238902_conjecture_1_R1_H2_R2
