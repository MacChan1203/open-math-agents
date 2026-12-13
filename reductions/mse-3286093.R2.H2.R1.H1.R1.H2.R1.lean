import OMAReductions.R_mse_3286093_R2_H2_R1_H1_R1

-- Reduction mse-3286093.R2.H2.R1.H1.R1.H2.R1 of step mse-3286093.R2.H2.R1.H1.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_mse_3286093_R2_H2_R1_H1_R1_H2_R1

open OMA.S_mse_3286093

private lemma coprime_of_collision {m n b d : ℕ}
    (hd : Odd d) (hb : d ∣ b) (hn : d ∣ n) (he : L 2 b = L m n)
    (hm : 0 < m) (hnp : 0 < n) : Nat.Coprime m d := by
  let g := m.gcd d
  have gd : g ∣ d := Nat.gcd_dvd_right m d
  have gm : g ∣ m := Nat.gcd_dvd_left m d
  have gb2 : g ∣ b ^ 2 := (gd.trans hb).trans (dvd_pow_self _ (by decide))
  have hs : g ∣ 2 ^ b + b ^ 2 := by
    change g ∣ L 2 b
    rw [he]
    exact Nat.dvd_add (gm.trans (dvd_pow_self _ hnp.ne'))
      ((gd.trans hn).trans (dvd_pow_self _ hm.ne'))
  have hg : g ∣ 2 ^ b := (Nat.dvd_add_iff_left gb2).mpr hs
  have co : Nat.Coprime d (2 ^ b) := (Nat.coprime_two_right.mpr hd).pow_right b
  have hx : g ∣ 1 := by
    rw [← co.gcd_eq_one]
    exact Nat.dvd_gcd gd hg
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hx)

/-- The finite range and the exterior of the strip, for all binary exponents. -/
def H1 : Prop :=
  ∀ m n b d : ℕ, 2 < m → m ≤ n → n < 5 * m → (9 ≤ m → n < 3 * m) →
    3 ≤ d → (m ^ n) ^ (d - 1) < (n ^ m) ^ d →
    (m < 27 ∨ 2 * m ≤ n) → L 2 b ≠ L m n

/-- Only a narrow strip remains. The odd common divisor must be coprime to m. -/
def H2 : Prop :=
  ∀ m n : ℕ, 27 ≤ m → m < n → n < 2 * m →
    let b := Nat.log 2 (m ^ n) + 1
    let divisor := b.gcd n
    let outer := (2 : ℕ) ^ (b / divisor)
    let inner := m ^ (n / divisor)
    n < b → 3 ≤ divisor → Odd divisor → Nat.Coprime m divisor → inner < outer →
    (outer - inner) * outer ^ (divisor - 1) + b ^ 2 ≤ n ^ m →
    (m ^ n) ^ (divisor - 1) < (n ^ m) ^ divisor →
    ((2 : ℝ) * (((b : ℝ) - n) * Real.log 2 - Real.log 2) < n * ((m : ℝ) - 2)) →
    ((2 : ℕ) ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ 2).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd (((2 : ℕ) ^ b).gcd (b ^ 2)) = (n ^ m).gcd (((2 : ℕ) ^ b).gcd (b ^ 2)) →
    b ≤ m * n →
    outer - inner ∣ n ^ m - b ^ 2 → L 2 b ≠ L m n

theorem main : H1 → H2 → OMA.R_mse_3286093_R2_H2_R1_H1_R1.H2 := by
  intro outside inside m n hm hmn b d outer inner hnb _ hio hfac hp h5 _ h3
    hreal hg1 hg2 hd3 ho hb hgap he
  by_cases h : m < 27 ∨ 2 * m ≤ n
  · exact outside m n b d hm hmn h5 h3 hd3 hp h he
  have hn : d ∣ n := Nat.gcd_dvd_right b n
  have cop : Nat.Coprime m d :=
    coprime_of_collision ho (Nat.gcd_dvd_left b n) hn he (by omega) (by omega)
  have hlt : m < n := by
    by_contra hle
    have hnm : n = m := by omega
    have hdm : d ∣ m := hn.trans (dvd_of_eq hnm)
    have g : d ∣ m.gcd d := Nat.dvd_gcd hdm (Nat.dvd_refl d)
    rw [cop.gcd_eq_one, Nat.dvd_one] at g
    omega
  exact inside m n (by omega) hlt (by omega) hnb hd3 ho cop hio hfac hp
    hreal hg1 hg2 hb hgap he

end OMA.R_mse_3286093_R2_H2_R1_H1_R1_H2_R1
