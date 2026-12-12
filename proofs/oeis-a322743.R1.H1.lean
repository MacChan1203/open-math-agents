import OMAReductions.R_oeis_a322743_R1

-- Parity observation: Chai Wah Wu, https://oeis.org/A322743.
-- Among all nonzero positions, a prime-producing flip must give 2.
-- Cancelling the common xor then recovers its unique position.
open OMA.S_oeis_a322743

theorem OMA.solution : OMA.R_oeis_a322743_R1.H1 := by
  intro x _ hx
  let s := (Finset.range (Nat.digits 2 x).length).filter fun i => (x ^^^ 2 ^ i).Prime
  change s.card ≤ 2
  have uniqueMask (i : ℕ) (hi : i ∈ s.erase 0) : 2 ^ i = x ^^^ 2 := by
    obtain ⟨hi0, his⟩ := Finset.mem_erase.mp hi
    have hp : (x ^^^ 2 ^ i).Prime := (Finset.mem_filter.mp his).2
    have he : x ^^^ 2 ^ i = 2 := by
      apply hp.eq_two_or_odd.resolve_right
      have hx0 := Nat.even_iff.mp hx
      have hi2 : 2 ∣ (2 : ℕ) ^ i := dvd_pow_self _ hi0
      rw [Nat.xor_mod_two_eq_one, hx0, Nat.mod_eq_zero_of_dvd hi2]
      simp
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using
      congrArg (fun n : ℕ => x ^^^ n) he
  have hcard : (s.erase 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp
      ((uniqueMask i hi).trans (uniqueMask j hj).symm)
  have hle : s.card - 1 ≤ (s.erase 0).card := Finset.pred_card_le_card_erase
  omega
