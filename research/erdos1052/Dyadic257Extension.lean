import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/- Dyadic exclusions at levels 42, 43 and 45 for the case of a sole repeated odd prime 257. The successor uniqueness and kernel balance lemmas come from the imported reductions; the modular witness argument follows AlfredMelson's reduction #49724. -/
namespace OMA.Dyadic257Extension

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem prime79164837199873 : Nat.Prime 79164837199873 := by
  refine lucas_primality 79164837199873 (5 : ZMod 79164837199873) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 79164837199873 - 1 = 2^43 * 3^2 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem prime39582418599937 : Nat.Prime 39582418599937 := by
  refine lucas_primality 39582418599937 (5 : ZMod 39582418599937) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 39582418599937 - 1 = 2^42 * 3^2 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem prime121418461963 : Nat.Prime 121418461963 := by
  refine lucas_primality 121418461963 (5 : ZMod 121418461963) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 121418461963 - 1 = 2^1 * 3^2 * 7^1 * 919^1 * 1048573^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 919)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1048573)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem prime474989023199233 : Nat.Prime 474989023199233 := by
  refine lucas_primality 474989023199233 (5 : ZMod 474989023199233) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 474989023199233 - 1 = 2^44 * 3^3 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem prime342625415401046017 : Nat.Prime 342625415401046017 := by
  refine lucas_primality 342625415401046017 (5 : ZMod 342625415401046017) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 342625415401046017 - 1 = 2^46 * 3^2 * 541^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h | h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 541)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem prime11923211009 : Nat.Prime 11923211009 := by
  refine lucas_primality 11923211009 (3 : ZMod 11923211009) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 11923211009 - 1 = 2^8 * 4337^1 * 10739^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h | h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 4337)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 10739)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

private theorem dyadic {d k : ℕ}
    (h : (fun r : ℕ => r^2%d)^[k] (257%d)+1=d) : d ∣ 257^(2^k)+1 := by
  have it (j : ℕ) : (fun r : ℕ => r^2%d)^[j] (257%d)=257^(2^j)%d := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,←Nat.pow_mod,←pow_mul,←pow_succ]
  rw [it] at h
  have H := Nat.div_add_mod (257^(2^k)) d
  refine ⟨257^(2^k)/d+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]; omega

theorem excluded {n k t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ht : Odd t) (he : n.factorization 257=2^k*t)
    (hk : k=42 ∨ k=43 ∨ k=45) : False := by
  let e := n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hsimple
  have hK := prime_dvd_prime_pow (e:=e) hz
  obtain ⟨step,-,unique,-,-,-,kern,-⟩ := facts hP hK E
  let K := 1+257^e
  have layer (d : ℕ) (hr : (fun r : ℕ => r^2%d)^[k] (257%d)+1=d) : d∣K := by
    apply (dyadic hr).trans
    change 257^(2^k)+1 ∣ 1+257^(n.factorization 257)
    rw [he,Nat.add_comm 1,pow_mul]
    simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (257^(2^k)) 1
  rcases hk with rfl | rfl | rfl
  · have h79164837199873 := kern 79164837199873 prime79164837199873 (by decide) (by decide) (layer 79164837199873 (by decide +kernel))
    have h39582418599937 := step 39582418599937 prime39582418599937 (by decide) (by decide) 79164837199873 h79164837199873 (by decide)
    have h163 := step 163 (by norm_num) (by decide) (by decide) 39582418599937 h39582418599937 (by decide)
    have h41 := step 41 (by norm_num) (by decide) (by decide) 163 h163 (by decide)
    have h121418461963 := step 121418461963 prime121418461963 (by decide) (by decide) 39582418599937 h39582418599937 (by decide)
    have h29 := step 29 (by norm_num) (by decide) (by decide) 121418461963 h121418461963 (by decide)
    exact (by decide : (41:ℕ)≠29) (unique 3 (by decide) (by decide) (by decide) 41 h41 29 h29 (by decide) (by decide))
  · have h474989023199233 := kern 474989023199233 prime474989023199233 (by decide) (by decide) (layer 474989023199233 (by decide +kernel))
    have h101 := step 101 (by norm_num) (by decide) (by decide) 474989023199233 h474989023199233 (by decide)
    have h317 := step 317 (by norm_num) (by decide) (by decide) 474989023199233 h474989023199233 (by decide)
    exact (by decide : (101:ℕ)≠317) (unique 3 (by decide) (by decide) (by decide) 101 h101 317 h317 (by decide) (by decide))
  · have h342625415401046017 := kern 342625415401046017 prime342625415401046017 (by decide) (by decide) (layer 342625415401046017 (by decide +kernel))
    have h235541 := step 235541 (by norm_num) (by decide) (by decide) 342625415401046017 h342625415401046017 (by decide)
    have h11923211009 := step 11923211009 prime11923211009 (by decide) (by decide) 342625415401046017 h342625415401046017 (by decide)
    exact (by decide : (235541:ℕ)≠11923211009) (unique 3 (by decide) (by decide) (by decide) 235541 h235541 11923211009 h11923211009 (by decide) (by decide))

theorem valuation_not {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    padicValNat 2 (n.factorization 257) ∉ ({42,43,45} : Finset ℕ) := by
  let e := n.factorization 257
  let k := padicValNat 2 e
  let t := Nat.divMaxPow e 2
  have hz : Nat.Prime 257 := by norm_num
  have he0 : e≠0 := (hz.factorization_pos_of_dvd hn.2.ne' ((simple_of_unique_repeated hn.2.ne' hs).1)).ne'
  have he : e=2^k*t := (Nat.pow_padicValNat_mul_divMaxPow 2 e).symm
  have ht : Odd t := Nat.not_even_iff_odd.mp (fun hh => Nat.not_dvd_divMaxPow (by decide : 1<2) he0 (even_iff_two_dvd.mp hh))
  intro hk
  exact excluded hn hs ht he (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hk)

end OMA.Dyadic257Extension
