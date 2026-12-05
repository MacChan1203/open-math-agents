import FormalConjectures.ErdosProblems.«549»

/-!
A red-blue coloring on fifteen vertices avoids the double star with bipartition sizes four and
eight. In red there is just one candidate for the degree-eight center, and in blue there are none.
The coloring is retained from the merged Left to Solve formalization (PR #719).
This revision builds on the shortened proofs in PRs #29058 and #64023.
Released under the Apache License, Version 2.0.
-/

open SimpleGraph Finset

private def sf : (Fin 4 ⊕ Fin 8) → (Fin 4 ⊕ Fin 8) → Bool
  | .inl i, .inr j => i = 0 ∨ j = 0
  | _, _ => false

private abbrev doubleStar : SimpleGraph (Fin 4 ⊕ Fin 8) := fromRel fun a b => sf a b

private lemma star_first (j : Fin 8) : doubleStar.Adj (.inl 0) (.inr j) := by
  simp [fromRel_adj, sf]

private lemma star_second (i : Fin 4) : doubleStar.Adj (.inl i) (.inr 0) := by
  simp [fromRel_adj, sf]

private lemma doubleStar_isTree : doubleStar.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨
    (connected_iff_exists_forall_reachable _).mpr ⟨.inl 0, fun
      | .inl i => (star_first 0).reachable.trans (star_second i).reachable.symm
      | .inr j => (star_first j).reachable⟩, ?_⟩
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card]
  decide +kernel

-- Vertex zero is joined to 1 through 8. Vertices 9 through 14 induce a clique.
-- Among 1 through 8 the only missing edges are the cross edges between 1 through 3
-- and 4 through 6, plus the edge from 7 to 8. The two six-vertex sets 1 through 6
-- and 9 through 14 are joined by a cycle that alternates between them.
private abbrev redForward (a b : Fin 15) : Prop :=
  a < b ∧ ((a = 0 ∧ b ≤ 8) ∨
    (1 ≤ a ∧ b ≤ 8 ∧ ¬ ((a ≤ 3 ∧ 4 ≤ b ∧ b ≤ 6) ∨ (a = 7 ∧ b = 8))) ∨
    9 ≤ a ∨
    (1 ≤ a ∧ a ≤ 6 ∧ 9 ≤ b ∧ (b.val - 9 = a.val - 1 ∨ b.val - 9 = a.val % 6)))

private def red : SimpleGraph (Fin 15) := fromRel redForward

private instance : DecidableRel red.Adj :=
  inferInstanceAs (DecidableRel (fromRel redForward).Adj)

-- A copy forces eight neighbors of its first center, and every vertex of
-- the copy lies in the union of the two centers' neighbor sets.
private lemma exclude (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj]
    (bound : ∀ a b, G.Adj a b → 8 ≤ G.degree a →
      (G.neighborFinset a ∪ G.neighborFinset b).card < 12) :
    ¬ doubleStar.IsContained G := by
  rintro ⟨f⟩
  let a := f (.inl 0)
  let b := f (.inr 0)
  have right (j : Fin 8) : f (.inr j) ∈ G.neighborFinset a :=
    (G.mem_neighborFinset a _).2 (f.toHom.map_adj (star_first j))
  have left (i : Fin 4) : f (.inl i) ∈ G.neighborFinset b :=
    (G.mem_neighborFinset b _).2 (f.toHom.map_adj (star_second i)).symm
  have deg : 8 ≤ G.degree a := by
    simpa only [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree] using
      Fintype.card_le_of_embedding
      (⟨fun j => ⟨_, right j⟩, fun _ _ h => Sum.inr.inj (f.injective (congrArg Subtype.val h))⟩ :
        Fin 8 ↪ G.neighborFinset a)
  let U := G.neighborFinset a ∪ G.neighborFinset b
  have cover : ∀ v : Fin 4 ⊕ Fin 8, f v ∈ U := fun
    | .inl i => mem_union_right _ (left i)
    | .inr j => mem_union_left _ (right j)
  have large : 12 ≤ U.card := by
    simpa using Fintype.card_le_of_embedding
      (⟨fun v => ⟨_, cover v⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩ : _ ↪ U)
  exact (bound a b (f.toHom.map_adj (star_first 0)) deg).not_ge large

theorem OMA.solution : type_of% @Erdos549.erdos_549 := by
  intro h
  have hramsey : diagonalGraphRamsey doubleStar = 15 :=
    h 4 (by decide) doubleStar doubleStar_isTree
      (fun _ _ => by simp [fromRel_adj, sf]) (fun _ _ => by simp [fromRel_adj, sf])
  let S : Set ℕ := {n | ∀ C : SimpleGraph (Fin n), doubleStar.IsContained C ∨ doubleStar.IsContained Cᶜ}
  change sInf S = 15 at hramsey
  have hmem : 15 ∈ S := hramsey ▸ Nat.sInf_mem (by
    by_contra hS
    simp [Set.not_nonempty_iff_eq_empty.mp hS] at hramsey)
  exact (hmem red).elim (exclude red (by decide +kernel)) (exclude redᶜ (by decide +kernel))
