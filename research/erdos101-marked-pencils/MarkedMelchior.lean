import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
open scoped Classical Affine

namespace MarkedMelchior

/-- The finite marked-pair budget for a linear set system. The labels are
lines, and `trace L` consists of the marked points on line `L`. -/
theorem marked_pair_budget {α ι : Type*} [DecidableEq α]
    (T : Finset α) (B : Finset ι) (trace : ι → Finset α)
    (hsub : ∀ L ∈ B, trace L ⊆ T)
    (hlin : ∀ L ∈ B, ∀ M ∈ B, ∀ p ∈ trace L, ∀ q ∈ trace L,
      p ≠ q → p ∈ trace M → q ∈ trace M → L = M) :
    ∑ L ∈ B, (trace L).offDiag.card ≤ T.offDiag.card := by
  classical
  have hd : (B : Set ι).PairwiseDisjoint (fun L => (trace L).offDiag) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro u hl hm
    have hs := Finset.mem_offDiag.mp hl
    have ht := Finset.mem_offDiag.mp hm
    exact hne (hlin L hL M hM u.1 hs.1 u.2 hs.2.1 hs.2.2 ht.1 ht.2.1)
  rw [← Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨L, hL, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.offDiag_mono (hsub L hL) hu

private theorem lattice_bound (j k : ℕ) :
    2*j*k + k ≤ k*k + j*(j+1) := by
  suffices (2:ℤ)*j*k+k ≤ (k:ℤ)*k+(j:ℤ)*(j+1) by exact_mod_cast this
  by_cases h : (k:ℤ) ≤ j
  · nlinarith [mul_nonneg (show 0 ≤ (j:ℤ)-k by omega)
         (show 0 ≤ (j:ℤ)+1-k by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ (k:ℤ)-j by omega)
         (show 0 ≤ (k:ℤ)-j-1 by omega)]

/-- Every integer j gives an upper bound on the total marked incidence.
The best of the j=2 and j=3 bounds is often sharper than I ≤ 4|B|. -/
theorem incidence_envelope {α ι : Type*} [DecidableEq α]
    (T : Finset α) (B : Finset ι) (trace : ι → Finset α)
    (hsub : ∀ L ∈ B, trace L ⊆ T)
    (hlin : ∀ L ∈ B, ∀ M ∈ B, ∀ p ∈ trace L, ∀ q ∈ trace L,
      p ≠ q → p ∈ trace M → q ∈ trace M → L = M) (j : ℕ) :
    (2*j)*(∑ L ∈ B, (trace L).card) ≤ T.offDiag.card + B.card*(j*(j+1)) := by
  have hpt (L : ι) :
      2*j*(trace L).card ≤ (trace L).offDiag.card+j*(j+1) := by
    rw [Finset.offDiag_card]
    have h := lattice_bound j (trace L).card
    omega
  calc
    (2*j)*(∑ L ∈ B, (trace L).card) = ∑ L ∈ B, 2*j*(trace L).card := by
      rw [Finset.mul_sum]
    _ ≤ ∑ L ∈ B, ((trace L).offDiag.card+j*(j+1)) :=
      Finset.sum_le_sum fun L _ => hpt L
    _ = (∑ L ∈ B, (trace L).offDiag.card) + B.card*(j*(j+1)) := by
      simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right (marked_pair_budget T B trace hsub hlin) _

/-- If every marked point lies on at least r lines from B, then the
per-line envelope bounds r times the size of the marked set.  This holds
over every division ring and in any affine dimension. -/
theorem affine_pencils {K V P : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [AffineSpace V P]
    (T : Finset P) (B : Finset (AffineSubspace K P)) (r j : ℕ)
    (hline : ∀ L ∈ B, ∃ a b : P, line[K, a, b] = L)
    (hrich : ∀ p ∈ T, r ≤ (B.filter (fun L => p ∈ L)).card) :
    (2*j)*(T.card*r) ≤ T.offDiag.card+B.card*(j*(j+1)) := by
  let trace (L : AffineSubspace K P) := T.filter (fun p => p ∈ L)
  have penv := incidence_envelope T B trace (fun L _ => Finset.filter_subset _ _) (by
    intro L hL M hM p hp q hq hpq hpM hqM
    obtain ⟨a,b,rfl⟩ := hline L hL
    obtain ⟨c,d,rfl⟩ := hline M hM
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hpM).2 (Finset.mem_filter.mp hqM).2 hpq)) j
  apply le_trans (Nat.mul_le_mul_left (2*j) _) penv
  calc
    T.card*r = ∑ _p ∈ T, r := by simp
    _ ≤ ∑ p ∈ T, (B.filter (fun L => p ∈ L)).card := Finset.sum_le_sum hrich
    _ = ∑ L ∈ B, (trace L).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)).symm

/-- Pair enumeration and the real Melchior inequality give the displayed
bound on the number of four-point lines in a configuration with no five
collinear. The geometric input is an explicit hypothesis. -/
theorem melchior_count {P t₂ t₃ t₄ : ℕ}
    (hpairs : P = 2*t₂+6*t₃+12*t₄)
    (hmel : t₄+3 ≤ t₂) :
    14*t₄+6*t₃+6 ≤ P := by omega

/-- Finite marked incidence bounds, retaining the triple-line correction.
Here P is the number of ordered distinct pairs of all configuration points,
and M is the corresponding number for the marked points. -/
theorem weighted_counts {P M I t₃ t₄ : ℕ}
    (hmel : 14*t₄+6*t₃+6 ≤ P)
    (h₂ : 4*I ≤ M+6*t₄)
    (h₃ : 6*I ≤ M+12*t₄) :
    28*I+18*t₃+18 ≤ 7*M+3*P ∧ 42*I+36*t₃+36 ≤ 7*M+6*P := by
  omega

/-- For a marked set containing at least two thirds of the n points, the
weighted Melchior bound excludes every pencil density at least 41/126. -/
theorem two_thirds_cutoff {n m I τ : ℝ} (hn : 0 < n)
    (hsize : m ≤ n) (hdense : 2*n ≤ 3*m) (hrich : τ*n*m ≤ I)
    (hweighted : 42*I+36 ≤ 7*m*(m-1)+6*n*(n-1)) :
    126*τ < 41 := by
  have hm : 0 < m := by linarith
  have hpoly := mul_nonneg (show 0 ≤ 3*m-2*n by linarith)
    (show 0 ≤ 9*n-7*m by linarith)
  by_contra! hτ
  have hprod := mul_nonneg (sub_nonneg.mpr hτ) (mul_nonneg hn.le hm.le)
  nlinarith

/-- Sixteen times the probability that a k-point line with i marked points
retains exactly d points when marked points are kept and the others are kept
independently with probability one half (for i ≤ k ≤ 4). -/
def retainedWeight (k i d : ℕ) : ℕ :=
  if i ≤ d then (k-i).choose (d-i) * 2^(4-(k-i)) else 0

/-- A per-line certificate for half-sampling. Multiply the weighted pair
bound by two to clear all denominators. -/
theorem thinning_line_certificate (k i : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 4) (hi : i ≤ k) :
    82*(if k=4 then i else 0) + 3*retainedWeight k i 2 ≤
      48*i.choose 2 + 26*i*(k-i) + 12*(k-i).choose 2 + 3*retainedWeight k i 4 := by
  interval_cases k <;> interval_cases i <;> decide

/-- Assume the expected Melchior inequality over thinnings, multiplied by
sixteen, and the three unordered-pair totals. The result retains the exact
finite-size correction, including the constant term. -/
theorem thinning_counts {ι : Type*} (B : Finset ι) (k i : ι → ℕ)
    (hk : ∀ L ∈ B, 2 ≤ k L ∧ k L ≤ 4 ∧ i L ≤ k L)
    (m u I : ℕ)
    (hI : I = ∑ L ∈ B, if k L=4 then i L else 0)
    (hmm : ∑ L ∈ B, (i L).choose 2 = m.choose 2)
    (hmu : ∑ L ∈ B, i L * (k L-i L) = m*u)
    (huu : ∑ L ∈ B, (k L-i L).choose 2 = u.choose 2)
    (hmel : 48 + ∑ L ∈ B, retainedWeight (k L) (i L) 4 ≤
      ∑ L ∈ B, retainedWeight (k L) (i L) 2) :
    41*I+72 ≤ 24*m.choose 2 + 13*m*u + 6*u.choose 2 := by
  have hs := Finset.sum_le_sum (s := B) (fun L hL => thinning_line_certificate
    (k L) (i L) (hk L hL).1 (hk L hL).2.1 (hk L hL).2.2)
  simp_rw [Finset.sum_add_distrib, Nat.mul_assoc 26, ← Finset.mul_sum] at hs
  rw [← hI, hmm, hmu, huu] at hs
  rw [Nat.mul_assoc 13]
  omega

/-- Half-sampling excludes every pencil density at least 77/246 on any set
of marked points containing at least two thirds of the whole configuration.
The real-valued premise is the preceding finite counting inequality. -/
theorem thinned_two_thirds_cutoff {n m u I τ : ℝ} (hn : 0 < n) (hu : 0 ≤ u)
    (hdecomp : n=m+u) (hdense : 2*n ≤ 3*m) (hrich : τ*n*m ≤ I)
    (hweighted : 41*I+72 ≤ 12*m*(m-1)+13*m*u+3*u*(u-1)) :
    246*τ < 77 := by
  have hm : 0 < m := by linarith
  have hpoly := mul_nonneg (show 0 ≤ m-2*u by linarith)
    (show 0 ≤ 5*m+9*u by linarith)
  by_contra! hτ
  have hprod := mul_nonneg (sub_nonneg.mpr hτ) (mul_nonneg hn.le hm.le)
  subst n
  nlinarith

end MarkedMelchior


#print axioms MarkedMelchior.incidence_envelope
#print axioms MarkedMelchior.affine_pencils
#print axioms MarkedMelchior.melchior_count
#print axioms MarkedMelchior.weighted_counts
#print axioms MarkedMelchior.two_thirds_cutoff
#print axioms MarkedMelchior.thinning_line_certificate
#print axioms MarkedMelchior.thinning_counts
#print axioms MarkedMelchior.thinned_two_thirds_cutoff
