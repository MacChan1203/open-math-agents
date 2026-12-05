import OMAReductions.R_oeis_a000009_R3_H1_R1

open OMA.S_oeis_a000009 OMA.R_oeis_a000009_R3
open scoped BigOperators

private def countTable : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate 200 0)
    (fun k counts => List.zipWith (· + ·) counts (List.replicate (k + 1) 0 ++ counts)) 200

private theorem countTable_spec (n : ℕ) (hn : n ≤ 200) :
    strictPartitionCount n = countTable.getD n 0 :=
  strictPartitionCount_eq_rec 200 n hn

private theorem countTable_length : countTable.length = 201 := by
  unfold countTable
  exact tbl_length 200
    (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate 200 0)
      (fun k counts => List.zipWith (· + ·) counts (List.replicate (k + 1) 0 ++ counts)) K)
    rfl (fun _ => rfl) 200

-- Beyond the table, append a part greater than 100 to each partition of 100.
private theorem count_large (m : ℕ) (hm : 200 < m) :
    strictPartitionCount 100 ≤ strictPartitionCount m := by
  rw [strictPartitionCount_eq_subsetCount, strictPartitionCount_eq_subsetCount]
  classical
  refine Finset.card_le_card_of_injOn (fun s => insert (m - 100) s) ?_ ?_
  · intro s hs
    have h := Finset.mem_filter.mp hs
    have hsSub := Finset.mem_powerset.mp h.1
    have hFresh : m - 100 ∉ s := by
      intro hmem
      have := (Finset.mem_Icc.mp (hsSub hmem)).2
      omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsSub hx)).1, by
          have := (Finset.mem_Icc.mp (hsSub hx)).2
          omega⟩
    · rw [Finset.sum_insert hFresh, h.2]
      omega
  · intro s hs t ht heq
    have fresh (u : Finset ℕ)
        (hu : u ∈ ((Finset.Icc 1 100).powerset.filter (fun v => ∑ x ∈ v, x = 100))) :
        m - 100 ∉ u := by
      intro hmem
      have := (Finset.mem_Icc.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1) hmem)).2
      omega
    simpa [Finset.erase_insert (fresh s hs), Finset.erase_insert (fresh t ht)] using
      congrArg (fun u : Finset ℕ => u.erase (m - 100)) heq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem countTable_values :
    countTable.getD 102 0 = 525016 ∧
    262508 < countTable.getD 100 0 ∧
    countTable.all (fun q => decide (q < 18 ∨ 525016 < 2 * q ∨ ¬ q ∣ 525016)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1.H1 := by
  refine ⟨525016, ⟨102, by decide, ?_⟩, ?_, by decide, by decide⟩
  · rw [countTable_spec 102 (by decide)]
    exact countTable_values.1.symm
  · rintro s ⟨m, _, rfl⟩ hlo hhi
    have hm : m ≤ 200 := by
      by_contra! hm
      have h := count_large m hm
      rw [countTable_spec 100 (by decide)] at h
      have := countTable_values.2.1
      omega
    have hmTable : m < countTable.length := by rw [countTable_length]; omega
    have hmem : strictPartitionCount m ∈ countTable := by
      rw [countTable_spec m hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmTable]
      simpa using (List.getElem_mem hmTable)
    have h := of_decide_eq_true (List.all_eq_true.mp countTable_values.2.2 _ hmem)
    exact h.resolve_left (by omega) |>.resolve_left (by omega)
