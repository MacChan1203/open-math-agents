import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2
import Mathlib.NumberTheory.Multiplicity

-- A rigid prime successor pair cannot occur at a scale of at least twelve.
-- The order of three forces the exponent to be large. The same order bounds
-- the prime by a fixed difference of powers.

namespace OMA.RigidPrimePair

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2 (root_order_data)
theorem ternary_power_exponent {t a : ℕ} (ha : a ≠ 0) (h : 2^t ∣ 3^a-1) : 2^t ∣ 4*a := by
  have hdiv : 2^(t+1) ∣ 3^(2*a)-1 := by
    have hfac : 3^(2*a)-1 = (3^a-1)*(3^a+1) := by
      rw [mul_comm 2 a, pow_mul]
      simpa [mul_comm] using Nat.pow_two_sub_pow_two ((3:ℕ)^a) 1
    rw [hfac, pow_succ]
    apply mul_dvd_mul h
    have hh : Odd ((3:ℕ)^a) := (show Odd (3:ℕ) by decide).pow
    obtain ⟨k,hk⟩ := hh
    exact ⟨k+1, by omega⟩
  have hne : (3:ℕ)^(2*a)-1 ≠ 0 := by
    have := Nat.one_lt_pow (show 2*a≠0 by omega) (by decide : 1 < (3:ℕ))
    omega
  have hval := (padicValNat_dvd_iff_le hne).mp hdiv
  have hLTE := padicValNat.pow_two_sub_one (x:=3) (by decide) (by decide)
    (show 2*a≠0 by omega) (show Even (2*a) from ⟨a, by omega⟩)
  apply (padicValNat_dvd_iff_le (show 4*a≠0 by omega)).mpr
  rw [padicValNat.mul (by decide) ha]
  rw [padicValNat.mul (by decide) ha] at hLTE
  have h4 : padicValNat 2 4 = 2 := padicValNat.prime_pow (p:=2) 2
  have h2 : padicValNat 2 2 = 1 := padicValNat_self
  norm_num only [Nat.reduceAdd, Nat.reduceSub, h4, h2] at hLTE ⊢
  omega

theorem rigid_arithmetic_impossible (s q e : ℕ) (hs : 12 ≤ s) (hq : q.Prime) (hq3 : 3 < q)
    (hd : q ∣ 1 + 3^(2^s)) (heq : q+7 = 8*3^e) : False := by
  obtain ⟨h2q,hper⟩ := root_order_data hq (by omega) hd
  obtain ⟨t,ht⟩ : ∃ t, s=t+2 := ⟨s-2, by omega⟩
  have ht8 : (2:ℕ)^(s+1) = 8*2^t := by rw [ht, Nat.add_assoc, pow_add]; ring
  have htq : q-1 = 8*(3^e-1) := by have := Nat.one_le_pow e 3 (by decide); omega
  rw [ht8,htq] at h2q
  have hte : 2^t ∣ 3^e-1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) h2q
  have he : e ≠ 0 := by intro h; simp [h] at heq; omega
  have hte4 := ternary_power_exponent he hte
  have he_low : 256 ≤ e := by
    have h10 : (2:ℕ)^10 ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2^t ≤ 4*e := Nat.le_of_dvd (by omega) hte4
    norm_num at h10
    omega
  obtain ⟨k,hk⟩ := hte4
  have h32 : 32*e = (2^(s+1))*k := by rw [ht8]; nlinarith only [hk]
  have hp : (3:ZMod q)^(32*e)=1 := by rw [h32,pow_mul,hper,one_pow]
  have heqz : (8:ZMod q)*3^e = 7 := by
    simpa using (congrArg (fun n : ℕ => (n : ZMod q)) heq).symm
  have hres := congrArg (fun x : ZMod q => x^32) heqz
  simp only [mul_pow, ← pow_mul, show e*32=32*e by omega, hp, mul_one] at hres
  have hbig : ((78123734840020416947238651135:ℕ):ZMod q)=0 := by
    norm_num at hres ⊢
    linear_combination hres
  have hN : q ∣ 3*26041244946673472315746217045 :=
    (ZMod.natCast_eq_zero_iff 78123734840020416947238651135 q).mp hbig
  have hqN : q ∣ 26041244946673472315746217045 := (hq.dvd_mul.mp hN).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega)

  have hsmall := Nat.le_of_dvd (by decide : 0 < 26041244946673472315746217045) hqN
  have hbigpow : (3:ℕ)^64 ≤ 3^e := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hbigpow
  omega


end OMA.RigidPrimePair

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2.H1 := by
  exact OMA.RigidPrimePair.rigid_arithmetic_impossible
