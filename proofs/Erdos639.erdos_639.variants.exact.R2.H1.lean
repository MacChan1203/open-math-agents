import OMAReductions.R_Erdos639_erdos_639_variants_exact_R2

/- For the small cases of Keevash and Sudakov, Theorem 1.1, restrict the
   pentagon and its complementary cycle to the first n vertices. -/
namespace SmallPentagon639

open Erdos639

def shade (x y : Fin 5) : Fin 2 :=
  if x + 1 = y ∨ y + 1 = x then 0 else 1

lemma noTriangle : ∀ x y z : Fin 5, x ≠ y → z ≠ x → z ≠ y →
    shade x z = shade x y → shade y z ≠ shade x y := by
  decide +kernel

def paint {n : ℕ} (h : n ≤ 5) : Sym2 (Fin n) → Fin 2 :=
  Sym2.lift ⟨fun x y => shade (Fin.castLE h x) (Fin.castLE h y),
    by intro x y; simp only [shade, or_comm]⟩

lemma allEdges {n : ℕ} (h : n ≤ 5) :
    uncoveredEdges (paint h) = {e : Sym2 (Fin n) | ¬e.IsDiag} := by
  apply Set.Subset.antisymm (fun _ he => he.1)
  intro e he
  refine ⟨he, ?_⟩
  intro x y hxy
  subst e
  have hne : x ≠ y := fun heq => he (Sym2.mk_isDiag_iff.mpr heq)
  rintro ⟨z, hzx, hzy, hx, hy⟩
  have inj := Fin.castLE_injective h
  exact noTriangle _ _ _ (inj.ne hne) (inj.ne hzx) (inj.ne hzy) hx hy

lemma edgeCount (n : ℕ) :
    {e : Sym2 (Fin n) | ¬e.IsDiag}.ncard = n.choose 2 := by
  rw [← Set.fintypeCard_eq_ncard]
  exact (Fintype.card_congr (Equiv.refl _ : ↥{e : Sym2 (Fin n) | ¬e.IsDiag} ≃
    {e : Sym2 (Fin n) // ¬e.IsDiag})).trans
    (Sym2.card_subtype_not_diag.trans (by rw [Fintype.card_fin]))

end SmallPentagon639

open SmallPentagon639 Erdos639

theorem OMA.solution : OMA.R_Erdos639_erdos_639_variants_exact_R2.H1 := by
  intro n h
  constructor
  · exact ⟨paint h, (congrArg Set.ncard (allEdges h)).trans (edgeCount n)⟩
  · rintro _ ⟨C, rfl⟩
    rw [← edgeCount n]
    exact Set.ncard_le_ncard fun _ he => he.1
