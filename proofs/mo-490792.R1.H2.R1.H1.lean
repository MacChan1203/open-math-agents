import OMAReductions.R_mo_490792_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Quadratic reciprocity transfers the nonsquare -1 modulo 7 to base 7 modulo N. -/

private lemma euler_seven :
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 7 = 6 → p ∣ 7 ^ (p / 2) + 1 := by
  intro p hp h4 h7
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp7 : (p : ZMod 7) = -1 := by
    rw [← ZMod.natCast_mod p 7, h7]
    decide
  have hleg : legendreSym p 7 = -1 := by
    have h := legendreSym.quadratic_reciprocity_one_mod_four (q := 7) h4 (by decide)
    have hval : legendreSym 7 (p : ℤ) = legendreSym 7 (-1) := by
      simp only [legendreSym, Int.cast_natCast, hp7, Int.cast_neg, Int.cast_one]
    norm_num only [Nat.cast_ofNat] at h
    rw [← h, hval, legendreSym.at_neg_one (by decide)]
    decide
  have he := legendreSym.eq_pow p 7
  rw [hleg] at he
  norm_num at he
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← he, neg_add_cancel]

private lemma leyland_mod4 (n : ℕ) (hn : n % 42 = 35) : (n^6 + 6^n) % 4 = 1 := by
  have h1 : n^6 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases show n % 4 = 1 ∨ n % 4 = 3 by omega with h|h <;> rw [h]
  have h2 : 4 ∣ 6^n := dvd_trans (by decide : 4 ∣ 6^2) (pow_dvd_pow 6 (by omega : 2 ≤ n))
  rw [Nat.add_mod, h1, Nat.mod_eq_zero_of_dvd h2]

private lemma leyland_mod7 (n : ℕ) (hn : n % 42 = 35) : (n^6 + 6^n) % 7 = 6 := by
  have h1 : n^6 % 7 = 0 := by
    rw [Nat.pow_mod, show n % 7 = 0 by omega]
  have h2 : 6^n % 7 = 6 := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.add_mod, h1, h2]

theorem OMA.solution : OMA.R_mo_490792_R1_H2_R1.H1 := by
  intro n hn hp
  exact euler_seven _ hp (leyland_mod4 n hn) (leyland_mod7 n hn)
