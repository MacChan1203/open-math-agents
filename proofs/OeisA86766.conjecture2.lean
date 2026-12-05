import FormalConjectures.OEIS.«86766»

/-! A086766 counterexample from the Mersenne Forum (https://archive.ph/zao2Y).
The candidate prime multiplied by 99 is a difference of squares.
Initial formalization by anmolspace in #945, with the block-1010 approach
formalized by diptobiswas in the preceding shorter disproof, #130099. -/

theorem OMA.disproof : ¬ (type_of% @OeisA86766.conjecture2) := by
  intro h
  refine h 1010 (by decide) (fun m hm => ?_) ?_
  · exact (by decide : ¬101 ∣ 10) ((by decide : Nat.Prime 101).dvd_of_dvd_pow
      (hm ▸ (by decide : 101 ∣ 1010)))
  change sInf {r | 0 < r ∧ (1010 * (∑ i ∈ Finset.range r, 10000^i) * 10 + 1).Prime} = 0
  refine Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem fun r ⟨hr, hp⟩ => ?_))
  let t := (100 : ℕ)^r
  let s := ∑ i ∈ Finset.range r, (10000 : ℕ)^i
  let c := 1010 * s * 10 + 1
  change c.Prime at hp
  have ht : 100 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 100) hr
  have hl : 1 ≤ 10*t := by omega
  have hg : s * 9999 + 1 = t * t := by
    rw [← mul_pow]
    exact geom_sum_mul_add 9999 r
  have hf : (10*t-1) * (10*t+1) = 99*c := by
    dsimp [c]
    zify [hl] at hg ⊢
    nlinarith only [hg]
  rcases hp.dvd_mul.mp (hf.symm ▸ dvd_mul_left c 99) with hd | hd <;>
    (have := Nat.le_of_dvd (by omega) hd
     zify [hl] at hf this
     nlinarith)
