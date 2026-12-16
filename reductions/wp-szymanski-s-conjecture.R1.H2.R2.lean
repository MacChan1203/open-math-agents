import OMAReductions.R_wp_szymanski_s_conjecture_R1

-- Reduction wp-szymanski-s-conjecture.R1.H2.R2 of step wp-szymanski-s-conjecture.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_wp_szymanski_s_conjecture_R1_H2_R2

open OMA.S_wp_szymanski_s_conjecture

/- A fixed vertex a may be inserted immediately after any other vertex b.
The new requests b → a and a → σ b can be spliced back together without
using any new dart. The number of fixed vertices strictly decreases even
when b itself was fixed. Thus it suffices to route cycle covers with no
loops. We separate covers containing a reciprocal pair from those whose
cycles all have length at least three. Both cases remain open here. -/

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ σ : Equiv.Perm (Fin n → Bool),
    (∀ v, σ v ≠ v) → (∃ v, σ (σ v) = v) → IsRoutable n σ

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ σ : Equiv.Perm (Fin n → Bool),
    (∀ v, σ (σ v) ≠ v) → IsRoutable n σ

lemma splice {n : ℕ} (σ τ : Equiv.Perm (Fin n → Bool))
    (a b : Fin n → Bool) (ha : σ a = a) (hab : a ≠ b)
    (hta : τ a = σ b) (htb : τ b = a)
    (rest : ∀ v, v ≠ a → v ≠ b → τ v = σ v)
    (h : IsRoutable n τ) : IsRoutable n σ := by
  classical
  obtain ⟨P, hp⟩ := h
  let owner : (Fin n → Bool) → (Fin n → Bool) := fun w => if w = a then b else w
  have routes : ∀ v, ∃ q : (hypercube n).Walk v (σ v),
      ∀ d ∈ q.darts, ∃ w, owner w = v ∧ d ∈ (P w).darts := by
    intro v
    by_cases va : v = a
    · subst v
      refine ⟨(SimpleGraph.Walk.nil : (hypercube n).Walk a a).copy rfl ha.symm, ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      simp at hd
    by_cases vb : v = b
    · subst v
      refine ⟨((P b).copy rfl htb).append ((P a).copy rfl hta), ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_copy,
        SimpleGraph.Walk.darts_copy, List.mem_append] at hd
      rcases hd with hd | hd
      · exact ⟨b, by simp [owner, hab.symm], hd⟩
      · exact ⟨a, by simp [owner], hd⟩
    · refine ⟨(P v).copy rfl (rest v va vb), ?_⟩
      intro d hd
      rw [SimpleGraph.Walk.darts_copy] at hd
      exact ⟨v, by simp [owner, va], hd⟩
  choose Q hQ using routes
  refine ⟨Q, ?_⟩
  intro u v huv
  rw [List.disjoint_iff_ne]
  intro d hd e he
  obtain ⟨x, hx, dx⟩ := hQ u d hd
  obtain ⟨y, hy, ey⟩ := hQ v e he
  have hxy : x ≠ y := fun eq => huv (hx.symm.trans ((congrArg owner eq).trans hy))
  have dis := hp x y hxy
  rw [List.disjoint_iff_ne] at dis
  exact dis d dx e ey

lemma eliminate {n : ℕ} (hn : 4 ≤ n)
    (base : ∀ σ : Equiv.Perm (Fin n → Bool), (∀ v, σ v ≠ v) → IsRoutable n σ) :
    ∀ σ : Equiv.Perm (Fin n → Bool), IsRoutable n σ := by
  classical
  let fixed := fun σ : Equiv.Perm (Fin n → Bool) =>
    Finset.univ.filter (fun v => σ v = v)
  have mem : ∀ σ v, v ∈ fixed σ ↔ σ v = v := by
    intro σ v
    simp [fixed]
  have aux : ∀ k : ℕ, ∀ σ, (fixed σ).card ≤ k → IsRoutable n σ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro σ hk
      by_cases ex : ∃ a, σ a = a
      · obtain ⟨a, ha⟩ := ex
        let b : Fin n → Bool := fun i => !(a i)
        have hab : a ≠ b := by
          intro eq
          let i : Fin n := ⟨0, by omega⟩
          have contra : a i = !(a i) := congrFun eq i
          cases hbit : a i <;> simp [hbit] at contra
        let τ := (Equiv.swap a b).trans σ
        have ta : τ a = σ b := by simp [τ]
        have tb : τ b = a := by simp [τ, ha]
        have rest : ∀ v, v ≠ a → v ≠ b → τ v = σ v := by
          intro v va vb
          change σ (Equiv.swap a b v) = σ v
          rw [Equiv.swap_apply_of_ne_of_ne va vb]
        have na : τ a ≠ a := by
          intro eq
          exact hab (σ.injective (ha.trans (eq.symm.trans ta)))
        have sub : fixed τ ⊂ fixed σ := by
          constructor
          · intro v hv
            have tv := (mem τ v).mp hv
            have va : v ≠ a := by
              intro eq
              exact na ((congrArg τ eq.symm).trans (tv.trans eq))
            have vb : v ≠ b := by
              intro eq
              exact va (tv.symm.trans ((congrArg τ eq).trans tb))
            exact (mem σ v).mpr ((rest v va vb).symm.trans tv)
          · intro back
            exact na ((mem τ a).mp (back ((mem σ a).mpr ha)))
        exact splice σ τ a b ha hab ta tb rest
          (ih (fixed τ).card (lt_of_lt_of_le (Finset.card_lt_card sub) hk) τ le_rfl)
      · exact base σ (fun v hv => ex ⟨v, hv⟩)
  exact fun σ => aux (fixed σ).card σ le_rfl

theorem main : H1 → H2 → OMA.R_wp_szymanski_s_conjecture_R1.H2 := by
  intro h₁ h₂ n hn
  apply eliminate hn
  intro σ hfix
  by_cases pair : ∃ v, σ (σ v) = v
  · exact h₁ n hn σ hfix pair
  · exact h₂ n hn σ (fun v hv => pair ⟨v, hv⟩)

end OMA.R_wp_szymanski_s_conjecture_R1_H2_R2
