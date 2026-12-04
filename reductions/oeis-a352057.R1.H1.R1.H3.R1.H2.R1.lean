import OMAReductions.R_oeis_a352057_R1_H1_R1_H3_R1

-- Credit: @MacChan1203

/-!
For an odd square root y, the consecutive factors (y-1)/2 and (y+1)/2
contain the powers of 2 and 5 in the product 80 * 10^k * u. If the
powers occur in the same factor, the core u has a quadratic expression.
If they occur in different factors, u has a coprime factorization with
a difference of one after the two factors are rescaled.
-/

namespace OMA.R_oeis_a352057_R1_H1_R1_H3_R1_H2_R1

open OMA.S_oeis_a352057

private theorem prime_pow_on_one_side {p m x z : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime x z) (hd : p^m ∣ x*z) : p^m ∣ x ∨ p^m ∣ z := by
  by_cases hx : p ∣ x
  · have hz : ¬ p ∣ z := by
      intro hz
      have hc := Nat.dvd_gcd hx hz
      rw [hcop.gcd_eq_one] at hc
      exact hp.ne_one (Nat.dvd_one.mp hc)
    exact Or.inl ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right m hz hd)
  · exact Or.inr ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_left m hx hd)

private theorem coprime_of_adjacent {x z : ℕ} (h : x+1 = z ∨ z+1 = x) :
    Nat.Coprime x z := by
  rcases h with h | h
  · rw [← h, Nat.coprime_self_add_right]
    simp
  · rw [← h, Nat.coprime_comm, Nat.coprime_self_add_right]
    simp

private theorem allowed_remainders {k u y : ℕ} (hy : y^2 = 320*(10^k*u)+1) :
    u % 11 ≠ 5 ∧ u % 11 ≠ 6 := by
  have hpow : (10 : ℕ)^k % 11 = 1 ∨ (10 : ℕ)^k % 11 = 10 := by
    clear hy
    induction k with
    | zero => exact Or.inl (by decide)
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod (10^k)]
      rcases ih with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h])
  have hy11 : (y % 11)^2 % 11 = ((10^k % 11)*(u % 11)+1) % 11 := by
    have h320 : 320 ≡ 1 [MOD 11] := by decide
    have hk : 10^k ≡ 10^k % 11 [MOD 11] := (Nat.mod_modEq _ _).symm
    have hu : u ≡ u % 11 [MOD 11] := (Nat.mod_modEq _ _).symm
    calc
      _ = y^2 % 11 := (Nat.pow_mod ..).symm
      _ = _ := by
        rw [hy]
        simpa only [Nat.ModEq, one_mul] using (h320.mul (hk.mul hu)).add (Nat.ModEq.refl 1)
  have htable : ∀ r : Fin 11, r.val^2 % 11 ≠ 6 ∧ r.val^2 % 11 ≠ 7 := by decide
  have hs := htable ⟨y % 11, Nat.mod_lt _ (by decide)⟩
  constructor <;> intro hu <;> rcases hpow with ht | ht <;> rw [ht, hu] at hy11
  · exact hs.1 hy11
  · exact hs.2 hy11
  · exact hs.2 hy11
  · exact hs.1 hy11

private theorem together {k u x z : ℕ} (hx : 0 < x)
    (hadj : x+1 = z ∨ z+1 = x) (hu : x*z = 80*10^k*u) (hd : 80*10^k ∣ x) :
    ∃ w : ℕ, 0 < w ∧ (u = w*(80*10^k*w+1) ∨ u = w*(80*10^k*w-1)) := by
  obtain ⟨w, hw⟩ := hd
  have hpos : 0 < w := by
    by_contra! hn
    have hz : w = 0 := by omega
    simp [hz] at hw
    omega
  have hcancel : w*z = u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 80*10^k by positivity)
    rwa [← Nat.mul_assoc, ← hw]
  refine ⟨w, hpos, ?_⟩
  rcases hadj with hh | hh
  · exact Or.inl (by rw [← hw, hh, hcancel])
  · have hz : z = 80*10^k*w-1 := by omega
    exact Or.inr (by rw [← hz, hcancel])

private theorem apart {k u x z : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hadj : x+1 = z ∨ z+1 = x) (hu : x*z = (2^(k+4)*5^(k+1))*u)
    (hxd : 2^(k+4) ∣ x) (hzd : 5^(k+1) ∣ z) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a*b = u ∧
      (2^(k+4)*a+1 = 5^(k+1)*b ∨ 5^(k+1)*b+1 = 2^(k+4)*a) := by
  obtain ⟨a, ha⟩ := hxd
  obtain ⟨b, hb⟩ := hzd
  have ha' : 0 < a := by
    by_contra! hn
    have hzero : a = 0 := by omega
    simp [hzero] at ha
    omega
  have hb' : 0 < b := by
    by_contra! hn
    have hzero : b = 0 := by omega
    simp [hzero] at hb
    omega
  have hadvd : a ∣ x := by
    rw [ha]
    exact Nat.dvd_mul_left _ _
  have hbdvd : b ∣ z := by
    rw [hb]
    exact Nat.dvd_mul_left _ _
  have hcop : Nat.Coprime a b :=
    ((coprime_of_adjacent hadj).coprime_dvd_left hadvd).coprime_dvd_right hbdvd
  have hcancel : a*b = u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(k+4)*5^(k+1) by positivity)
    calc
      (2^(k+4)*5^(k+1))*(a*b) = (2^(k+4)*a)*(5^(k+1)*b) := by ring
      _ = x*z := by rw [← ha, ← hb]
      _ = _ := hu
  exact ⟨a, b, ha', hb', hcop, hcancel, by rwa [← ha, ← hb]⟩

/-- The allocation in which the full powers of 2 and 5 are together. -/
def H1 : Prop := ∀ k u w : ℕ, 10^7 ≤ u → u % 10 = 3 → u % 11 ≠ 5 → u % 11 ≠ 6 →
  NonzeroDigitsAre u 3 → 0 < w →
  u ≠ w * (80 * 10^k * w + 1) ∧ u ≠ w * (80 * 10^k * w - 1)

/-- The allocation in which the full powers of 2 and 5 are apart. -/
def H2 : Prop := ∀ k a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
  10^7 ≤ a * b → a * b % 10 = 3 → a * b % 11 ≠ 5 → a * b % 11 ≠ 6 →
  NonzeroDigitsAre (a * b) 3 →
  2^(k+4) * a + 1 ≠ 5^(k+1) * b ∧ 5^(k+1) * b + 1 ≠ 2^(k+4) * a

theorem main : H1 → H2 → OMA.R_oeis_a352057_R1_H1_R1_H3_R1.H2 := by
  intro same split k u hu hunit hd _ y hy
  obtain ⟨hrem₅, hrem₆⟩ := allowed_remainders hy
  have hodd : y % 2 = 1 := by
    have hy2 : y^2 % 2 = 1 := by rw [hy]; omega
    rw [Nat.pow_mod] at hy2
    have hlt := Nat.mod_lt y (by decide : 0 < 2)
    by_contra! h
    have hz : y % 2 = 0 := by omega
    simp [hz] at hy2
  let x := y/2
  have hyform : y = 2*x+1 := by dsimp [x]; omega
  have hprod : x*(x+1) = 80*10^k*u := by
    rw [hyform] at hy
    nlinarith only [hy]
  have hx : 0 < x := by
    have hpos : 0 < 80*10^k*u := by positivity
    by_contra! h
    have hzero : x = 0 := by omega
    simp [hzero] at hprod
    omega
  have hscale : 2^(k+4)*5^(k+1) = 80*10^k := by
    rw [pow_add (2:ℕ), pow_add (5:ℕ), show (10:ℕ) = 2*5 by decide, mul_pow]
    norm_num
    ring
  have hprod' : x*(x+1) = (2^(k+4)*5^(k+1))*u := by simpa only [hscale] using hprod
  have h2 : 2^(k+4) ∣ x*(x+1) := ⟨5^(k+1)*u, by rw [hprod']; ring⟩
  have h5 : 5^(k+1) ∣ x*(x+1) := ⟨2^(k+4)*u, by rw [hprod']; ring⟩
  have hcop := coprime_of_adjacent (x := x) (z := x+1) (Or.inl rfl)
  have h25 : Nat.Coprime (2^(k+4)) (5^(k+1)) :=
    (show Nat.Coprime 2 5 by decide).pow _ _
  have same_case (s : ℕ) (hs : 0 < s) (t : ℕ) (ht : s+1 = t ∨ t+1 = s)
      (hst : s*t = 80*10^k*u) (h₂ : 2^(k+4) ∣ s) (h₅ : 5^(k+1) ∣ s) : False := by
    have hdvd : 80*10^k ∣ s := by
      simpa only [hscale] using h25.mul_dvd_of_dvd_of_dvd h₂ h₅
    obtain ⟨w, hw, he⟩ := together hs ht hst hdvd
    rcases he with he | he
    · exact (same k u w hu hunit hrem₅ hrem₆ hd hw).1 he
    · exact (same k u w hu hunit hrem₅ hrem₆ hd hw).2 he
  have split_case (s t : ℕ) (hs : 0 < s) (ht : 0 < t) (hst : s+1 = t ∨ t+1 = s)
      (he : s*t = (2^(k+4)*5^(k+1))*u) (h₂ : 2^(k+4) ∣ s) (h₅ : 5^(k+1) ∣ t) : False := by
    obtain ⟨a, b, ha, hb, hc, hab, heq⟩ := apart hs ht hst he h₂ h₅
    have claim := split k a b ha hb hc (by simpa only [hab] using hu)
      (by simpa only [hab] using hunit) (by simpa only [hab] using hrem₅)
      (by simpa only [hab] using hrem₆)
      (by simpa only [hab] using hd)
    exact heq.elim claim.1 claim.2
  rcases prime_pow_on_one_side (by decide : Nat.Prime 2) hcop h2 with h₂ | h₂ <;>
    rcases prime_pow_on_one_side (by decide : Nat.Prime 5) hcop h5 with h₅ | h₅
  · exact same_case x hx (x+1) (Or.inl rfl) hprod h₂ h₅
  · exact split_case x (x+1) hx (by omega) (Or.inl rfl) hprod' h₂ h₅
  · exact split_case (x+1) x (by omega) hx (Or.inr rfl) (by rwa [Nat.mul_comm (x+1) x]) h₂ h₅
  · exact same_case (x+1) (by omega) x (Or.inr rfl) (by rwa [Nat.mul_comm (x+1) x]) h₂ h₅

end OMA.R_oeis_a352057_R1_H1_R1_H3_R1_H2_R1
