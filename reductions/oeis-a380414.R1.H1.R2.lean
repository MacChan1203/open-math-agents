import OMAReductions.R_oeis_a380414_R1

-- Credit: @MacChan1203
-- OEIS A380414, Conjecture 1. The cut is immediately inside the level at 8.
-- The first excluded even input 114 gives 12, so the interval is sharp.

namespace OMA.R_oeis_a380414_R1_H1_R2

open OMA.S_oeis_a380414

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma outer_block :
    ∀ k : Fin 57,
      Nat.totient (2 + Nat.totient (3 + Nat.totient (4 +
        Nat.totient (5 + Nat.totient (7 + Nat.totient (8 + 2 * k.val))))))
        ∈ ({1, 2, 4, 6, 8} : Finset ℕ) := by
  decide +kernel

/-- A finite indexing lemma for the noncomputable prime-power enumeration. -/
def H1 : Prop :=
  q 0 = 2 ∧ q 1 = 3 ∧ q 2 = 4 ∧ q 3 = 5 ∧ q 4 = 7 ∧ q 5 = 8

/-- A uniform bound at a fixed depth, before any of the six outer operations. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ k : ℕ, k ≤ 56 ∧ inner (m + 6) m = 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a380414_R1.H1 := by
  intro hq hb n hn
  rcases hq with ⟨h0, h1, h2, h3, h4, h5⟩
  change inner n n ∈ ({1, 2, 4, 6, 8} : Finset ℕ)
  by_cases hs : n < 6
  · interval_cases n <;>
      simp only [inner, Nat.reduceSub, h0, h1, h2, h3, h4] <;> decide +kernel
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 6 := ⟨n - 6, by omega⟩
  obtain ⟨k, hk, ht⟩ := hb m
  have e0 : m + 6 - (m + 6) = 0 := by omega
  have e1 : m + 6 - (m + 5) = 1 := by omega
  have e2 : m + 6 - (m + 4) = 2 := by omega
  have e3 : m + 6 - (m + 3) = 3 := by omega
  have e4 : m + 6 - (m + 2) = 4 := by omega
  have e5 : m + 6 - (m + 1) = 5 := by omega
  rw [inner, inner, inner, inner, inner, inner, e0, e1, e2, e3, e4, e5,
    h0, h1, h2, h3, h4, h5, ht]
  exact outer_block ⟨k, by omega⟩

end OMA.R_oeis_a380414_R1_H1_R2
