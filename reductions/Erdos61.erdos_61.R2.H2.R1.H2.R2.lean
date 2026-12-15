import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1

-- Reduction Erdos61.erdos_61.R2.H2.R1.H2.R2 of step Erdos61.erdos_61.R2.H2.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R2

open Filter SimpleGraph
open scoped Classical

-- Linear-size bounded-degree extraction (the maximum-degree form of
-- Roedl's theorem). F represents an induced restriction of G or its
-- complement. Only the two invariants needed downstream are requested.
def H1 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ H : SimpleGraph (Fin m),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
        (¬∃ g : Fin m ↪ Fin n, H = G.comap g) →
        ∃ (s : ℕ) (F : SimpleGraph (Fin s)), n ≤ C * s ∧
          (∀ v, d * (Finset.univ.filter fun w => F.Adj v w).card ≤ s) ∧
          ((¬∃ g : Fin m ↪ Fin s, H = F.comap g) ∨
           (¬∃ g : Fin m ↪ Fin s, Hᶜ = F.comap g)) ∧
          max F.indepNum F.cliqueNum ≤ max G.indepNum G.cliqueNum

-- The remaining sparse problem can choose its own degree threshold
-- after seeing H. Either forbidden pattern must be handled.
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ H : SimpleGraph (Fin m),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    ∃ d k : ℕ, 2 ≤ d ∧ 0 < k ∧
      ∀ᶠ s in atTop, ∀ F : SimpleGraph (Fin s),
        (∀ v, d * (Finset.univ.filter fun w => F.Adj v w).card ≤ s) →
        ((¬∃ g : Fin m ↪ Fin s, H = F.comap g) ∨
         (¬∃ g : Fin m ↪ Fin s, Hᶜ = F.comap g)) →
        s ≤ (max F.indepNum F.cliqueNum) ^ k

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R2_H2_R1.H2 := by
  intro extract sparse m hm H hH
  obtain ⟨d, k, hd, hk, hs⟩ := sparse m hm H hH
  obtain ⟨C, hC, he⟩ := extract m hm H hH d hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hs
  refine ⟨k + k, by omega, ?_⟩
  filter_upwards [he, eventually_ge_atTop (C * max C N)] with n hn hn'
  intro G hfree
  obtain ⟨s, F, hsize, hdeg, havoid, hmono⟩ := hn G hfree
  have hlarge : max C N ≤ s := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left h hC).not_ge (hn'.trans hsize)
  have hCs := (le_max_left C N).trans hlarge
  have hNs := (le_max_right C N).trans hlarge
  have hpow : s ≤ (max G.indepNum G.cliqueNum) ^ k :=
    (hN s hNs F hdeg havoid).trans (Nat.pow_le_pow_left hmono k)
  have hb : n ≤ (max G.indepNum G.cliqueNum) ^ (k + k) := by
    rw [pow_add]
    exact hsize.trans (Nat.mul_le_mul (hCs.trans hpow) hpow)
  rcases le_total G.indepNum G.cliqueNum with h | h
  · exact Or.inr (by simpa only [max_eq_right h] using hb)
  · exact Or.inl (by simpa only [max_eq_left h] using hb)

end OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R2
