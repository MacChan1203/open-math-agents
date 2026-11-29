module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import FormalConjecturesForMathlib.Geometry.«2d»
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.MvPolynomial.Degrees

public section

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

def H3 : Prop :=
  let ev (p : ℝ²) (P : MvPolynomial (Fin 2) ℝ) := eval (fun i => p i) P
  let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
  ∀ d : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S V1 V2 V3 : Finset ℝ², S.card ≤ n →
    V1 ⊆ S → V2 ⊆ S → V3 ⊆ S → Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
    ∀ F G H : MvPolynomial (Fin 2) ℝ, Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ T2 : Finset (S × S × S), ρ * (n : ℝ) ^ 2 ≤ (T2.card : ℝ) →
        (T2 : Set (S × S × S)).InjOn (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
        (∀ t ∈ T2, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
          ev t.1 F = 0 ∧ ev t.2.1 G = 0 ∧ ev t.2.2 H = 0 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧ (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
          Collinear ℝ ({(t.1 : ℝ²), (t.2.1 : ℝ²), (t.2.2 : ℝ²)} : Set ℝ²)) →
        ∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²) (r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧ let I := Set.Ioo (-r) r
          let C := fun h => ContinuousOn h I
          C α ∧ C β ∧ C γ ∧ C f₁ ∧ C f₂ ∧ C f₃ ∧ Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧
          (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
          (∀ x ∈ I, ev (e.symm (g α x)) F = 0 ∧ ev (e.symm (g β x)) G = 0 ∧ ev (e.symm (g γ x)) H = 0) ∧
          (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
            ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
              ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
                 (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
                 (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) ∧
          (∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I,
            Collinear ℝ ({g α x₁, g β x₂, g γ x₃} : Set ℝ²) ↔ f₁ x₁ + f₂ x₂ + f₃ x₃ = 0)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3


/-!
# A counterexample to the three-colour extraction step in the reduction of Erdős Problem 101

The positive real cubic parameters in each ordered pair have disjoint ranges. The third
parameter is negative; these three points are collinear on the cubic parametrized by
(t, t³). This gives a quadratic family of distinct secants with three disjoint supports.
The proposed chart quantifies over all affine subspaces, including the entire plane.

An earlier counterexample to the uncoloured extraction step is credited in upstream issue
46165. Its prior Lean implementation is due to NonEstSpes in research/erdos101/CubicCounterexample.lean, commit
62d58b6d6f5fdf797004bc49343d1b480f65b387 of NonEstSpes/open-math-agents.
ChristFollower873461 used the full-plane obstruction for a related step in upstream PR 45453.
-/

namespace MacCubicCurve
open MvPolynomial

noncomputable def cubic : MvPolynomial (Fin 2) ℝ :=
  X (1 : Fin 2) - X (0 : Fin 2) ^ 3

lemma cubic_irreducible : Irreducible cubic := by
  rw [cubic, sub_eq_add_neg, ← one_mul (X (1 : Fin 2) : MvPolynomial _ ℝ)]
  apply MvPolynomial.irreducible_mul_X_add
  · exact one_ne_zero
  · simp
  · intro h
    rw [vars_neg] at h
    have h' := vars_pow (X (0 : Fin 2) : MvPolynomial _ ℝ) 3 h
    simpa using h'
  · exact isUnit_one.isRelPrime_left

lemma cubic_totalDegree : cubic.totalDegree = 3 := by
  rw [cubic, sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
  · simp [totalDegree_X_pow]
  · simp [totalDegree_X_pow]

end MacCubicCurve

namespace Cubic101

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def point (t : ℝ) : Plane := !₂[t, t ^ 3]

theorem root_of_mem {a b x : ℝ} (h : point x ∈ line[ℝ, point a, point b]) :
    x = a ∨ x = b ∨ x = -(a+b) := by
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hr
  have hx := congrArg (fun z : Plane => z 0) hr
  have hy := congrArg (fun z : Plane => z 1) hr
  change r * (b - a) + a = x at hx
  change r * (b^3 - a^3) + a^3 = x^3 at hy
  have hf : (x-a) * (x-b) * (x+a+b) = 0 := by
    linear_combination (b^2+a*b+a^2) * hx - hy
  rcases mul_eq_zero.mp hf with hab | hab
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hb))
  · exact Or.inr (Or.inr (by linarith))

theorem collinear_third {a b : ℝ} (hab : a ≠ b) :
    Collinear ℝ ({point a, point b, point (-(a+b))} : Set Plane) := by
  have h : point (-(a+b)) ∈ line[ℝ, point a, point b] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(-(a+b)-a)/(b-a), ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    ext i
    fin_cases i
    · change (-(a+b)-a)/(b-a) * (b-a) + a = -(a+b)
      field_simp [sub_ne_zero.mpr hab.symm]
      <;> ring
    · change (-(a+b)-a)/(b-a) * (b^3-a^3) + a^3 = (-(a+b))^3
      field_simp [sub_ne_zero.mpr hab.symm]
      <;> ring
  exact collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ _ _) (right_mem_affineSpan_pair ℝ _ _) h

theorem pair_eq_of_line_eq {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hab : a < b) (hcd : c < d)
    (h : line[ℝ, point a, point b] = line[ℝ, point c, point d]) : a = c ∧ b = d := by
  have hcL : point c ∈ line[ℝ, point a, point b] := h ▸ left_mem_affineSpan_pair ℝ _ _
  have hdL : point d ∈ line[ℝ, point a, point b] := h ▸ right_mem_affineSpan_pair ℝ _ _
  rcases root_of_mem hcL with h1|h1|h1 <;> rcases root_of_mem hdL with h2|h2|h2 <;>
    constructor <;> linarith

end Cubic101

namespace Cubic101
open EuclideanGeometry Finset
open scoped Classical

theorem dense_colored (m : ℕ) (hm : 0 < m) :
    ∃ S V1 V2 V3 : Finset ℝ², S.card ≤ 8*m ∧
      V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧ Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      (∀ p ∈ S, ∃ x, p = point x) ∧
      ∃ T : Finset (S × S × S), T.card = m^2 ∧
        (T : Set (S × S × S)).InjOn (fun t => line[ℝ,(t.1 : ℝ²),(t.2.1 : ℝ²)]) ∧
        ∀ t ∈ T, (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3 ∧
          (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
          (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ (t.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
          (t.2.1 : ℝ²) 1 ≠ (t.2.2 : ℝ²) 1 ∧
          Collinear ℝ ({(t.1 : ℝ²),(t.2.1 : ℝ²),(t.2.2 : ℝ²)} : Set ℝ²) := by
  classical
  let a (i : Fin m) : ℝ := (i.val : ℝ) + 1
  let b (j : Fin m) : ℝ := (m : ℝ) + j.val + 1
  let c (k : Fin (2*m)) : ℝ := -((m : ℝ) + k.val + 2)
  let V1 := univ.image (fun i => point (a i))
  let V2 := univ.image (fun j => point (b j))
  let V3 := univ.image (fun k => point (c k))
  let S := (V1 ∪ V2) ∪ V3
  have ha (i) : 0 < a i := by dsimp [a]; positivity
  have hab (i j) : a i < b j := by
    have hi : ((i : Fin m).val : ℝ) < m := by exact_mod_cast i.isLt
    dsimp [a,b]; linarith [show (0:ℝ) ≤ (j.val : ℝ) by positivity]
  have hcneg (k) : c k < 0 := by
    dsimp [c]
    exact neg_neg_of_pos (by positivity)
  have hbpos (j) : 0 < b j := by dsimp [b]; positivity
  have hbc (j k) : c k < b j := (hcneg k).trans (hbpos j)
  have hac (i k) : c k < a i := (hcneg k).trans (ha i)
  have hV1 : V1 ⊆ S := subset_trans (subset_union_left (s₁ := V1) (s₂ := V2)) subset_union_left
  have hV2 : V2 ⊆ S := subset_trans (subset_union_right (s₁ := V1) (s₂ := V2)) subset_union_left
  have hV3 : V3 ⊆ S := subset_union_right
  have imgdis {I J : Type} [Fintype I] [Fintype J] (u : I → ℝ) (v : J → ℝ)
      (hne : ∀ i j, u i ≠ v j) :
      Disjoint (univ.image fun i => point (u i)) (univ.image fun j => point (v j)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, he⟩ := mem_image.mp hq
    exact hne i j (congrArg (fun z : ℝ² => z 0) he.symm)
  have in1 (i) : point (a i) ∈ V1 := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have in2 (j) : point (b j) ∈ V2 := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  have in3 (k) : point (c k) ∈ V3 := mem_image.mpr ⟨k,mem_univ _,rfl⟩
  let k (i j : Fin m) : Fin (2*m) := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have hc (i j) : c (k i j) = -a i-b j := by dsimp [a,b,c,k]; push_cast; ring
  let t (ij : Fin m × Fin m) : S × S × S :=
    (⟨_, hV1 (in1 ij.1)⟩, ⟨_, hV2 (in2 ij.2)⟩, ⟨_, hV3 (in3 (k ij.1 ij.2))⟩)
  have params {i j : Fin m × Fin m} (h₁ : a i.1 = a j.1) (h₂ : b i.2 = b j.2) : i = j := by
    dsimp [a,b] at h₁ h₂
    apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast add_right_cancel h₁
    · exact_mod_cast add_left_cancel (add_right_cancel h₂)
  have injt : Function.Injective t := by
    intro i j h
    exact params (congrArg (fun s : S × S × S => (s.1 : ℝ²) 0) h)
      (congrArg (fun s : S × S × S => (s.2.1 : ℝ²) 0) h)
  let e : (Fin m × Fin m) ↪ (S × S × S) := ⟨t,injt⟩
  refine ⟨S,V1,V2,V3,?_,hV1,hV2,hV3,imgdis a b (fun i j => (hab i j).ne),
    imgdis a c (fun i j => (hac i j).ne'),imgdis b c (fun i j => (hbc i j).ne'),?_,
    univ.map e,?_,?_,?_⟩
  · have h1 : V1.card ≤ m := by simpa [V1] using (card_image_le (s := univ) (f := fun i => point (a i)))
    have h2 : V2.card ≤ m := by simpa [V2] using (card_image_le (s := univ) (f := fun j => point (b j)))
    have h3 : V3.card ≤ 2*m := by simpa [V3] using (card_image_le (s := univ) (f := fun k => point (c k)))
    dsimp only [S]
    have hu := card_union_le V1 V2
    have hv := card_union_le (V1 ∪ V2) V3
    omega
  · intro p hp
    rcases mem_union.mp hp with h12|h3
    · rcases mem_union.mp h12 with h1|h2
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1; exact ⟨_,rfl⟩
      · obtain ⟨j, _, rfl⟩ := mem_image.mp h2; exact ⟨_,rfl⟩
    · obtain ⟨j, _, rfl⟩ := mem_image.mp h3; exact ⟨_,rfl⟩
  · simp [sq]
  · intro u hu v hv he
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := mem_map.mp hv
    have h := pair_eq_of_line_eq (ha i.1) (ha j.1) (hab i.1 i.2) (hab j.1 j.2) he
    exact congrArg e (params h.1 h.2)
  · intro u hu
    obtain ⟨⟨i,j⟩, _, rfl⟩ := mem_map.mp hu
    have ab := (hab i j).ne
    have ac := (hac i (k i j)).ne'
    have bc := (hbc j (k i j)).ne'
    have cube : Function.Injective (fun x : ℝ => x^3) :=
      (show Odd (3:ℕ) from ⟨1,rfl⟩).pow_injective
    refine ⟨in1 i,in2 j,in3 _,ab,ac,bc,fun h => ab (cube h),fun h => ac (cube h),
      fun h => bc (cube h),?_⟩
    change Collinear ℝ ({point (a i),point (b j),point (c (k i j))} : Set ℝ²)
    rw [hc, show -a i - b j = -(a i + b j) by ring]
    exact collinear_third (hab i j).ne

end Cubic101

open EuclideanGeometry

theorem OMA.top_obstructs_graph_condition (r : ℝ) (hr : 0 < r) (α β γ : ℝ → ℝ) :
    let g (f : ℝ → ℝ) (x : ℝ) : ℝ² := !₂[x, f x]
    let I := Set.Ioo (-r) r
    ¬ (∀ L : AffineSubspace ℝ ℝ², ∀ p₁ p₂ q : ℝ², p₁ ≠ p₂ → p₁ ∈ L → p₂ ∈ L → q ∈ L →
       ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ y ∈ I,
         ¬ ((p₁ = g α x₁ ∧ p₂ = g α x₂ ∧ (q = g β y ∨ q = g γ y)) ∨
            (p₁ = g β x₁ ∧ p₂ = g β x₂ ∧ (q = g α y ∨ q = g γ y)) ∨
            (p₁ = g γ x₁ ∧ p₂ = g γ x₂ ∧ (q = g α y ∨ q = g β y)))) := by
  intro g I h
  have h₀ : 0 ∈ I := ⟨by change -r < 0; linarith, hr⟩
  have hhalf : r / 2 ∈ I := ⟨by change -r < r / 2; linarith, by change r / 2 < r; linarith⟩
  have hne : g α 0 ≠ g α (r / 2) := by
    intro he
    have hc := congrArg (fun p : ℝ² => p 0) he
    change 0 = r / 2 at hc
    linarith
  exact h ⊤ (g α 0) (g α (r / 2)) (g β 0) hne (by simp) (by simp) (by simp)
    0 h₀ (r / 2) hhalf 0 h₀ (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)

open MvPolynomial MacCubicCurve Cubic101 EuclideanGeometry

/-- The three-colour extraction step fails on the real cuspidal cubic. -/
theorem OMA.counterexample_three_colour :
    ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro H
  obtain ⟨N, all⟩ := H 3 (1 / 64) (by norm_num)
  let m := N + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨S,V1,V2,V3,hS,sub1,sub2,sub3,dis12,dis13,dis23,graph,T,cardT,inj,triples⟩ :=
    dense_colored m hm
  have density : (1 / 64 : ℝ) * (↑(8*m) : ℝ)^2 ≤ T.card := by
    rw [cardT]
    push_cast
    nlinarith
  have hdeg : 2 ≤ cubic.totalDegree := by rw [cubic_totalDegree]; decide
  have evaluate (p : ↥S) : eval (fun i => (p : ℝ²) i) cubic = 0 := by
    obtain ⟨x, hx⟩ := graph p p.property
    rw [hx]
    simp [cubic, Cubic101.point]
  have chart := all (8*m) (by dsimp [m]; omega) S V1 V2 V3 hS
    sub1 sub2 sub3 dis12 dis13 dis23 cubic cubic cubic
    cubic_irreducible cubic_irreducible cubic_irreducible hdeg hdeg hdeg
    cubic_totalDegree.le cubic_totalDegree.le cubic_totalDegree.le T density inj (by
      intro t ht
      obtain ⟨h₁,h₂,h₃,rest⟩ := triples t ht
      exact ⟨h₁,h₂,h₃,evaluate t.1,evaluate t.2.1,evaluate t.2.2,rest⟩)
  obtain ⟨_,r,α,β,γ,_,_,_,hr,_,_,_,_,_,_,_,_,_,_,_,avoid,_⟩ := chart
  exact OMA.top_obstructs_graph_condition r hr α β γ avoid

#print axioms OMA.counterexample_three_colour
