import OMAReductions.R_Erdos85_erdos_85_R1_H2_R1

-- Reduction Erdos85.erdos_85.R1.H2.R1.H1.R2 of step Erdos85.erdos_85.R1.H2.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2

open SimpleGraph
open OMA.R_Erdos85_erdos_85_R1
open scoped Classical

/- Pick the last deficient order before the record M. The deletion
obstruction forces its left neighbor up. Applying it once more, now
from the right neighbor with degree parameter d - 1, pins down the
depth of the dip. Only a unit dip followed by a flat tail survives. -/

/-- Exclude a terminal dip with a regular right-hand witness. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d M : ℕ,
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    Erdos85.f (n - 1) = d + 1 → Erdos85.f n = d →
    (∀ j, n < j → j < M → Erdos85.f j = d + 1) →
    (∃ G : SimpleGraph (Fin (n + 1)), ¬ cycleGraph 4 ⊑ G ∧
      d ≤ G.minDegree ∧ G.IsRegularOfDegree d) → False

/-- Exclude a terminal dip when every right-hand witness has excess degree. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d M : ℕ,
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    Erdos85.f (n - 1) = d + 1 → Erdos85.f n = d →
    (∀ j, n < j → j < M → Erdos85.f j = d + 1) →
    (∃ G : SimpleGraph (Fin (n + 1)), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree) →
    (∀ G : SimpleGraph (Fin (n + 1)), ¬ cycleGraph 4 ⊑ G → d ≤ G.minDegree →
      ∃ v, d < G.degree v) → False

lemma forced_parity {m M d : ℕ} (hm : 0 < m) (hlt : m < M)
    (hr : M ≤ m + d + 2) (hh : d + 1 < Erdos85.f M)
    (hlo : Erdos85.f m ≤ d) : Even (M - m) := by
  obtain ⟨G, hf, hg⟩ := lt_threshold_iff.mp hh
  exact (obstruction hm hlt hr hlo G hf hg).1

theorem main : H1 → H2 → OMA.R_Erdos85_erdos_85_R1_H2_R1.H1 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max 4 (max A B), ?_⟩
  intro t ht d M _hearly hlt hr _he ho hh hfirst _hgraphs
  by_contra! hbad
  let S := (Finset.range M).filter (fun j => Erdos85.f j ≤ d)
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hbad⟩
  have hs : S.Nonempty := ⟨t, htS⟩
  let n := S.max' hs
  have htn : t ≤ n := Finset.le_max' S t htS
  have hnS : n ∈ S := Finset.max'_mem S hs
  obtain ⟨hm, hlo⟩ := Finset.mem_filter.mp hnS
  have hn : n < M := Finset.mem_range.mp hm
  have hnear : M ≤ n + d + 2 := by omega
  have hp := forced_parity (by omega : 0 < n) hn hnear hh hlo
  obtain ⟨k, hk⟩ := hp
  obtain ⟨r, hr'⟩ := ho
  have htail : ∀ j, n < j → j < M → Erdos85.f j = d + 1 := by
    intro j hj hjM
    have hu := hfirst j hjM
    by_contra hne
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjM, by omega⟩
    exact (Nat.not_le_of_gt hj) (Finset.le_max' S j hjS)
  have hleft : Erdos85.f (n - 1) = d + 1 := by
    have hu := hfirst (n - 1) (by omega)
    by_contra hne
    obtain ⟨a, ha'⟩ := forced_parity (m := n - 1) (by omega) (by omega)
      (by omega) hh (by omega)
    omega
  have hright := htail (n + 1) (by omega) (by omega)
  have heq : Erdos85.f n = d := by
    by_contra hne
    obtain ⟨a, ha'⟩ := forced_parity (m := n) (M := n + 1) (d := d - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have hex := lt_threshold_iff.mp (show d < Erdos85.f (n + 1) by omega)
  by_cases reg : ∃ G : SimpleGraph (Fin (n + 1)), ¬ cycleGraph 4 ⊑ G ∧
      d ≤ G.minDegree ∧ G.IsRegularOfDegree d
  · exact ha n (by omega) d M hn hnear ⟨k, hk⟩ ⟨r, hr'⟩ hh hfirst hleft heq htail reg
  · apply hb n (by omega) d M hn hnear ⟨k, hk⟩ ⟨r, hr'⟩ hh hfirst hleft heq htail hex
    intro G hf hg
    by_contra! hnone
    apply reg
    refine ⟨G, hf, hg, ?_⟩
    intro v
    exact le_antisymm (hnone v) (hg.trans (G.minDegree_le_degree v))

end OMA.R_Erdos85_erdos_85_R1_H2_R1_H1_R2
