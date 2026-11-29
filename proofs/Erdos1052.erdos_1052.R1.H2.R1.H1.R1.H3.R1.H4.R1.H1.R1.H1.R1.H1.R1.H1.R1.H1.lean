import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

import Mathlib.Data.Nat.GCD.BigOperators
namespace SquareCompletion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

theorem completion_divides {n F : ℕ} (hpos : 0 < n) (hd : F ∣ n)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) :
    F * ∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p ∣ n := by
  classical
  obtain ⟨m, hm⟩ := hd
  have hF : F ≠ 0 := by rintro rfl; simp_all
  have hm0 : m ≠ 0 := by rintro rfl; simp_all
  have hprod : (∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p) ∣ m := by
    refine (Finset.prod_dvd_prod_of_subset _ m.primeFactors (fun p => p) ?_).trans m.prod_primeFactors_dvd
    intro p hp
    obtain ⟨hpf, h3, hodd⟩ := Finset.mem_filter.mp hp
    have hpn := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpf,
      (Nat.dvd_of_mem_primeFactors hpf).trans (Dvd.intro m hm.symm), hpos.ne'⟩
    have he := hpar p hpn h3
    rw [hm, Nat.factorization_mul hF hm0, Finsupp.coe_add, Pi.add_apply] at he
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_of_mem_primeFactors hpf, ?_, hm0⟩
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd h
    omega
  rw [hm]
  exact Nat.mul_dvd_mul_left F hprod

theorem full_block {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) :
    let F := 1 + 2 ^ padicValNat 2 n
    F * ∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p ∣ n := by
  refine completion_divides hn.2 ?_ hpar
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  rw [prod_eq_two_mul hn, Nat.factorization_def n Nat.prime_two] at hd
  have hpow : 2 ∣ (2 : ℕ) ^ padicValNat 2 n := dvd_pow_self _ ha.ne'
  have hc : (1 + 2 ^ padicValNat 2 n).Coprime 2 :=
    Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  exact hc.dvd_of_dvd_mul_left hd

theorem odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n)
    (hpar : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) :
    let F := 1 + 2 ^ padicValNat 2 n
    F * ∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p ∣
      n / 2 ^ n.factorization 2 := by
  let F := 1 + 2 ^ padicValNat 2 n
  let T := F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1)
  change F * (∏ p ∈ T, p) ∣ n / 2 ^ n.factorization 2
  have hpow : 2 ∣ (2 : ℕ) ^ padicValNat 2 n := dvd_pow_self _ ha.ne'
  have hcop : F.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by dsimp [F]; omega))
  have hprod : (∏ p ∈ T, p).Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  apply (Nat.Coprime.pow_right (n.factorization 2) (Nat.coprime_mul_iff_left.mpr ⟨hcop, hprod⟩)).dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)]
  exact full_block hn ha hpar

end SquareCompletion

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n hn ha hpar
  exact SquareCompletion.odd_part hn ha hpar
