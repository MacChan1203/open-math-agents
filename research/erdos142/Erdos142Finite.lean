import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! Finite case of Erdős problem 142. The witness and the one-step upper bound
are kernel checked. For equality at 116, the numerical input at 115 is the final
row of Fausto A. C. Cariboni's published table, https://oeis.org/A003004/b003004.txt.
The upstream definition is pinned to formal-conjectures 9097e2f90e66. -/

namespace Erdos142Finite

/-- Bit number `i` is set exactly when `i` belongs to the witness. -/
def mask : ℕ := 159495486800282880394693938118621918

def witness : Finset ℕ := (Finset.Icc 1 116).filter (fun i => mask.testBit i = true)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem witness_card : witness.card = 68 := by decide

theorem witness_subset : witness ⊆ Finset.Icc 1 116 := Finset.filter_subset _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem difference_test : ∀ d : Fin 29, 0 < d.val →
    mask &&& (mask >>> d.val) &&& (mask >>> (2*d.val)) &&&
      (mask >>> (3*d.val)) &&& (mask >>> (4*d.val)) = 0 := by decide

theorem witness_free : (witness : Set ℕ).IsAPOfLengthFree 5 := by
  rintro s hsub ⟨a, d, hcard, hs⟩
  have terms (i : ℕ) (hi : (i : ℕ∞) < 5) : a + i * d ∈ witness := by
    apply hsub
    rw [hs]
    exact ⟨i, hi, by simp⟩
  have h0 : a ∈ witness := by simpa using terms 0 (by decide)
  have h4 : a + 4*d ∈ witness := terms 4 (by decide)
  have ha := Finset.mem_Icc.mp (witness_subset h0)
  have hb := Finset.mem_Icc.mp (witness_subset h4)
  have hd : 0 < d := by
    by_contra! he
    have he' : d = 0 := by omega
    subst d
    have hs' : s = {a} := by
      rw [hs]
      ext x
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · intro hx
        have hx' : x = a := hx
        exact ⟨0, by decide, by simp [hx']⟩
    rw [hs'] at hcard
    simp at hcard
  have bits (i : ℕ) (hi : (i : ℕ∞) < 5) : mask.testBit (a+i*d) = true :=
    (Finset.mem_filter.mp (terms i hi)).2
  have hw := congrArg (fun x : ℕ => x.testBit a) (difference_test ⟨d, by omega⟩ hd)
  have hb0 : mask.testBit a = true := (Finset.mem_filter.mp h0).2
  have hb1 : mask.testBit (a+d) = true := by simpa using bits 1 (by decide)
  have hb2 := bits 2 (by decide)
  have hb3 := bits 3 (by decide)
  have hb4 := bits 4 (by decide)
  simp [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm _ a,
    hb0, hb1, hb2, hb3, hb4] at hw

private theorem bounded (k N : ℕ) : BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro m ⟨S, hS, _, rfl⟩
  exact Finset.card_le_card hS

/-- Unconditional lower bound on the exact quantity in Erdős problem 142. -/
theorem lower_bound : 68 ≤ Set.IsAPOfLengthFree.maxCard 5 116 := by
  exact le_csSup (bounded 5 116) ⟨witness, witness_subset, witness_free, witness_card⟩

/-- Deleting the new endpoint can decrease cardinality by at most one. -/
theorem step_bound (k N : ℕ) : Set.IsAPOfLengthFree.maxCard k (N+1) ≤
    Set.IsAPOfLengthFree.maxCard k N + 1 := by
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, rfl⟩
    intro t ht h
    by_contra! hlen
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    exact Set.not_isAPOfLength_empty (lt_trans (by decide : (0:ℕ∞)<1) hlen) (ht' ▸ h)
  · rintro m ⟨S, hS, hfree, rfl⟩
    have sub : S.erase (N+1) ⊆ Finset.Icc 1 N := by
      intro x hx
      obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hS hx)
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
    have free : (↑(S.erase (N+1)) : Set ℕ).IsAPOfLengthFree k := by
      intro t ht
      exact hfree t (fun x hx => Finset.mem_of_mem_erase (ht hx))
    have bound : (S.erase (N+1)).card ≤ Set.IsAPOfLengthFree.maxCard k N :=
      le_csSup (bounded k N) ⟨_, sub, free, rfl⟩
    by_cases hn : N+1 ∈ S
    · have hc := Finset.card_erase_add_one hn
      omega
    · rw [Finset.erase_eq_of_notMem hn] at bound
      omega

/-- The upper bound at 115 is the published terminal entry of OEIS A003004. -/
theorem exact_given_previous (previous : Set.IsAPOfLengthFree.maxCard 5 115 ≤ 67) :
    Set.IsAPOfLengthFree.maxCard 5 116 = 68 := by
  have hu := step_bound 5 115
  have hl := lower_bound
  change Set.IsAPOfLengthFree.maxCard 5 116 ≤ _ at hu
  omega

end Erdos142Finite
