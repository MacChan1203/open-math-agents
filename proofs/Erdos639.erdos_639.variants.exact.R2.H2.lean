import OMAReductions.R_Erdos639_erdos_639_variants_exact_R2
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/- Theorem 1.1 of Keevash and Sudakov, J. Combin. Theory B 90 (2004).
   The marked auxiliary results below are reused from Genbox, PR 616,
   open-math-agents (Apache-2.0). This file specializes the argument
   to the exceptional six-vertex case.
-/

open Finset SimpleGraph
open scoped Sym2

namespace Case2Of639

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos639.erdos_639.variants.exact.lean#L39-L40 (via LTS Wiki)
private lemma color_eq_of_ne (r b c : Fin 2) (hrb : r ≠ b) (hcr : c ≠ r) : c = b :=
  (by decide : ∀ r b c : Fin 2, r ≠ b → c ≠ r → c = b) r b c hrb hcr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos639.erdos_639.variants.exact.lean#L319-L320 (via LTS Wiki)
private def MonoTriangle {V : Type} (C : Sym2 V → Fin 2) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ k, C s(a, b) = k ∧ C s(a, c) = k ∧ C s(b, c) = k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos639.erdos_639.variants.exact.lean#L322-L352 (via LTS Wiki)
private lemma one_triangle_six {V : Type} [Fintype V] (hV : Fintype.card V = 6)
    (C : Sym2 V → Fin 2) : ∃ a b c, MonoTriangle C a b c := by
  classical
  have hn : 0 < Fintype.card V := by omega
  let x : V := Classical.choice (Fintype.card_pos_iff.mp hn)
  let U : Set V := {x}ᶜ
  have hU : Fintype.card U = 5 := by
    change Fintype.card ↥(({x} : Set V)ᶜ) = 5
    rw [Fintype.card_compl_set, hV, Fintype.card_unique]
  let f : Fin 5 ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hU])
  have hp : ∀ k : Fin 5 → Fin 2, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      k a = k b ∧ k a = k c := by decide
  obtain ⟨i, j, l, hij, hil, hjl, cij, cil⟩ := hp fun i => C s(x, (f i : V))
  let a : V := f i
  let b : V := f j
  let c : V := f l
  have hxy (i : Fin 5) : x ≠ (f i : V) := Ne.symm (f i).property
  have hne {i j : Fin 5} (hne : i ≠ j) : (f i : V) ≠ (f j : V) :=
    fun h => hne (f.injective (Subtype.ext h))
  let r := C s(x, a)
  have cxb : C s(x, b) = r := cij.symm
  have cxc : C s(x, c) = r := cil.symm
  by_cases cab : C s(a, b) = r
  · exact ⟨x, a, b, hxy i, hxy j, hne hij, r, rfl, cxb, cab⟩
  by_cases cac : C s(a, c) = r
  · exact ⟨x, a, c, hxy i, hxy l, hne hil, r, rfl, cxc, cac⟩
  by_cases cbc : C s(b, c) = r
  · exact ⟨x, b, c, hxy j, hxy l, hne hjl, r, cxb, cxc, cbc⟩
  let k := C s(a, b)
  exact ⟨a, b, c, hne hij, hne hil, hne hjl, k, rfl,
    color_eq_of_ne r k _ (Ne.symm cab) cac, color_eq_of_ne r k _ (Ne.symm cab) cbc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos639.erdos_639.variants.exact.lean#L354-L359 (via LTS Wiki)
private lemma shared_opposite : ∀ r a b c a' b' c' : Fin 2,
      ((¬ (a = r ∧ b = r)) ∧ (¬ (a = r ∧ c = r)) ∧ (¬ (b = r ∧ c = r))) →
      ((¬ (a' = r ∧ b' = r)) ∧ (¬ (a' = r ∧ c' = r)) ∧ (¬ (b' = r ∧ c' = r))) →
      (a ≠ r ∧ a' ≠ r) ∨ (b ≠ r ∧ b' ≠ r) ∨ (c ≠ r ∧ c' ≠ r) := by
  intro r a b c a' b' c' ha hb
  tauto

/-- If the first triangle were unique, every outside vertex would have at least two links
of the other color to it. The three outside vertices would then form a second triangle. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos639.erdos_639.variants.exact.lean#L363-L404 (via LTS Wiki)
private lemma two_triangles_six {V : Type} [Fintype V] (hV : Fintype.card V = 6)
    (C : Sym2 V → Fin 2) {a b c : V} (hTriangle : MonoTriangle C a b c) :
    ∃ d e f, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ MonoTriangle C d e f := by
  classical
  obtain ⟨hab, hac, hbc, r, cab, cac, cbc⟩ := hTriangle
  let U : Finset V := ({a, b, c} : Finset V)ᶜ
  have hU : U.card = 3 := by
    rw [show U = ({a, b, c} : Finset V)ᶜ from rfl, Finset.card_compl, hV]
    simp [card_insert_of_notMem, hab, hac, hbc]
  have hout (d : V) (hd : d ∈ U) : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [U] using hd
  by_contra hnone
  have hno (d e f : V) (hd : d ∈ U) : ¬ MonoTriangle C d e f := by
    intro ht
    obtain ⟨hda, hdb, hdc⟩ := hout d hd
    exact hnone ⟨d, e, f, hda, hdb, hdc, ht⟩
  have at_most_one (d : V) (hd : d ∈ U) :
      (¬ (C s(d, a) = r ∧ C s(d, b) = r)) ∧
      (¬ (C s(d, a) = r ∧ C s(d, c) = r)) ∧
      (¬ (C s(d, b) = r ∧ C s(d, c) = r)) := by
    obtain ⟨hda, hdb, hdc⟩ := hout d hd
    refine ⟨?_, ?_, ?_⟩
    · exact fun ⟨cda, cdb⟩ => hno d a b hd ⟨hda, hdb, hab, r, cda, cdb, cab⟩
    · exact fun ⟨cda, cdc⟩ => hno d a c hd ⟨hda, hdc, hac, r, cda, cdc, cac⟩
    · exact fun ⟨cdb, cdc⟩ => hno d b c hd ⟨hdb, hdc, hbc, r, cdb, cdc, cbc⟩
  have cout (d e : V) (hd : d ∈ U) (he : e ∈ U) (hne : d ≠ e) : C s(d, e) = r := by
    by_contra hk
    obtain ⟨hda, hdb, hdc⟩ := hout d hd
    obtain ⟨hea, heb, hec⟩ := hout e he
    have hcommon (v : V) (hdv : d ≠ v) (hev : e ≠ v)
        (cdv : C s(d, v) ≠ r) (cev : C s(e, v) ≠ r) : False :=
      hno d e v hd ⟨hne, hdv, hev, C s(d, e), rfl,
        color_eq_of_ne r _ _ (Ne.symm hk) cdv, color_eq_of_ne r _ _ (Ne.symm hk) cev⟩
    rcases shared_opposite r _ _ _ _ _ _ (at_most_one d hd) (at_most_one e he) with ha | hb | hc
    · exact hcommon a hda hea ha.1 ha.2
    · exact hcommon b hdb heb hb.1 hb.2
    · exact hcommon c hdc hec hc.1 hc.2
  obtain ⟨d, e, f, hde, hdf, hef, hUE⟩ := Finset.card_eq_three.mp hU
  have hd : d ∈ U := by simp [hUE]
  have he : e ∈ U := by simp [hUE]
  have hf : f ∈ U := by simp [hUE]
  exact hno d e f hd ⟨hde, hdf, hef, r, cout d e hd he hde, cout d f hd hf hdf,
    cout e f he hf hef⟩

open Erdos639

/-- At least five of the fifteen pairs are covered. Count these pairs
    directly in the off-diagonal, without constructing an auxiliary graph. -/
lemma sixBound (C : Sym2 (Fin 6) → Fin 2) : (uncoveredEdges C).ncard ≤ 10 := by
  classical
  obtain ⟨a, b, c, ht⟩ := one_triangle_six (Fintype.card_fin 6) C
  obtain ⟨d, e, f, hda, hdb, hdc, hu⟩ := two_triangles_six (Fintype.card_fin 6) C ht
  obtain ⟨hab, hac, hbc, r, ab, ac, bc⟩ := ht
  obtain ⟨hde, hdf, hef, k, de, df, ef⟩ := hu
  let B : Finset (Sym2 (Fin 6)) := {s(a,b), s(a,c), s(b,c), s(d,e), s(d,f)}
  have size : B.card = 5 := by
    simp [B, card_insert_of_notMem, hab, hac, hbc, hda.symm, hdb.symm, hdc.symm, hdf, hef]
  have blocked {x y z : Fin 6} {i : Fin 2} (zx : z ≠ x) (zy : z ≠ y)
      (xy : C s(x,y) = i) (xz : C s(x,z) = i) (yz : C s(y,z) = i) :
      s(x,y) ∉ uncoveredEdges C := by
    exact fun h => h.2 x y rfl ⟨z, zx, zy, xz.trans xy.symm, yz.trans xy.symm⟩
  have flip (x y : Fin 6) : C s(x,y) = C s(y,x) := congrArg C Sym2.eq_swap
  have separate : Disjoint (uncoveredEdges C) (B : Set (Sym2 (Fin 6))) := by
    apply Set.disjoint_left.mpr
    intro p hp hb
    simp only [Finset.mem_coe, B, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact blocked hac.symm hbc.symm ab ac bc hp
    · exact blocked hab.symm hbc ac ab ((flip c b).trans bc) hp
    · exact blocked hab hac bc ((flip b a).trans ab) ((flip c a).trans ac) hp
    · exact blocked hdf.symm hef.symm de df ef hp
    · exact blocked hde.symm hef df de ((flip f e).trans ef) hp
  have sub : uncoveredEdges C ∪ (B : Set (Sym2 (Fin 6))) ⊆ {p | ¬p.IsDiag} := by
    rintro p (hp | hp)
    · exact hp.1
    · simp only [Finset.mem_coe, B, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [hab, hac, hbc, hde, hdf]
  have count : {p : Sym2 (Fin 6) | ¬p.IsDiag}.ncard = 15 := by
    rw [← Set.fintypeCard_eq_ncard]
    exact (Fintype.card_congr (Equiv.refl _ : ↥{p : Sym2 (Fin 6) | ¬p.IsDiag} ≃
      {p : Sym2 (Fin 6) // ¬p.IsDiag})).trans
      (Sym2.card_subtype_not_diag.trans (by rw [Fintype.card_fin]; decide))
  have h := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq separate, Set.ncard_coe_finset, size, count] at h
  omega

end Case2Of639

theorem OMA.solution : OMA.R_Erdos639_erdos_639_variants_exact_R2.H2 := by
  obtain ⟨C, hC, _⟩ := Erdos639.erdos_639.variants.six_vertices
  refine ⟨⟨C, hC⟩, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact Case2Of639.sixBound D
