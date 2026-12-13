import OMAStatements.S_mse_5099977

-- Credit: @MacChan1203
-- R2. Sieve the primes in (n, 2n] by a single forbidden class per
-- relevant small prime. Primes dividing n or n^2 - 1 are redundant.

namespace OMA.R_mse_5099977_R2

open scoped Classical

-- A bounded witness for each index, including the range beyond 1150.
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 2048 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ k ≤ 176 ∧ (n+k).Prime ∧ (n*k+1).Prime

-- Every composite second value has a small obstruction outside the
-- exceptional factors. The converse follows since the value exceeds n.
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → (n+k).Prime →
    (¬ (n*k+1).Prime ↔
      ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ ¬ r ∣ n * (n^2 - 1) ∧ r ∣ n*k+1)

-- The remaining counting problem. Each relevant r forbids one residue
-- of p modulo r, given by n*p = n^2 - 1 modulo r. Count the union once.
def H3 : Prop :=
  ∀ n : ℕ, 2048 < n → ¬ (n+1).Prime →
    let primes := (Finset.Ioc n (2*n)).filter Nat.Prime
    (primes.filter (fun p => ∃ r : ℕ, r.Prime ∧ r ≤ n ∧
      ¬ r ∣ n * (n^2 - 1) ∧ r ∣ (n*p+1 - n^2))).card < primes.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_5099977.main := by
  classical
  intro small criterion count n hn
  by_cases h : n ≤ 2048
  · obtain ⟨k, hk, hkn, _, hp, hq⟩ := small n hn h
    exact ⟨k, hk, hkn, hp, hq⟩
  by_cases hfirst : (n+1).Prime
  · exact ⟨1, le_rfl, by omega, hfirst, by simpa using hfirst⟩
  let S := (Finset.Ioc n (2*n)).filter Nat.Prime
  let bad := fun p : ℕ => ∃ r : ℕ, r.Prime ∧ r ≤ n ∧
    ¬ r ∣ n * (n^2 - 1) ∧ r ∣ (n*p+1 - n^2)
  have fewer : (S.filter bad).card < S.card := count n (by omega) hfirst
  have survives : ∃ p ∈ S, ¬ bad p := by
    by_contra hnone
    apply (not_le_of_gt fewer)
    apply Finset.card_le_card
    intro p hp
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    by_contra hgood
    exact hnone ⟨p, hp, hgood⟩
  obtain ⟨p, hp, good⟩ := survives
  obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  let k := p - n
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have e : n+k = p := by dsimp [k]; omega
  have hpk : (n+k).Prime := by rw [e]; exact hprime
  refine ⟨k, hk, hkn, hpk, ?_⟩
  by_contra hc
  apply good
  have he : n*p+1 - n^2 = n*k+1 := by
    rw [← e, show n*(n+k)+1 = n^2 + (n*k+1) by ring, Nat.add_sub_cancel_left]
  change ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ ¬ r ∣ n * (n^2 - 1) ∧ r ∣ (n*p+1 - n^2)
  rw [he]
  exact (criterion n k hn hk hkn hpk).mp hc

end OMA.R_mse_5099977_R2
