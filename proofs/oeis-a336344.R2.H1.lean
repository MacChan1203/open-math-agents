import OMAReductions.R_oeis_a336344_R2

/-! Exact continued-fraction certificates for the seven progressions. -/
namespace OMA.A336344SevenFamilies
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R2 (terminal prepend)

/-- Normalize the numerator immediately after a new quotient is prepended. -/
lemma advance {p a b l : ℕ} (q : ℕ) (hq : 0 < q)
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) (hp : q*a+b = p) :
    0 < a ∧ a < p ∧ Nat.gcd p a = 1 ∧ cfLen p a = l+1 := by
  rw [← hp]
  exact prepend q hq h

lemma family1 (t : ℕ) :
    1 ≤ (72*t+155) ∧ (72*t+155) ≤ (108*t+234) ∧ Nat.gcd (108*t+234) (72*t+155) = 1 ∧
    cfLen ((108*t+234) ^ 2) ((72*t+155) ^ 2) = 2 * cfLen (108*t+234) (72*t+155) := by
  have a0 := terminal (3) (by omega)
  have a1 := advance (p := 36*t+76) (12*t+25) (by omega) a0 (by ring)
  have a2 := advance (p := 36*t+79) (1) (by omega) a1 (by ring)
  have a3 := advance (p := 72*t+155) (1) (by omega) a2 (by ring)
  have a4 := advance (p := 108*t+234) (1) (by omega) a3 (by ring)
  have ha : cfLen (108*t+234) (72*t+155) = 5 := by
    exact a4.2.2.2
  have b0 := terminal (3) (by omega)
  have b1 := advance (p := 27*t+58) (9*t+19) (by omega) b0 (by ring)
  have b2 := advance (p := 243*t+525) (9) (by omega) b1 (by ring)
  have b3 := advance (p := 270*t+583) (1) (by omega) b2 (by ring)
  have b4 := advance (p := 513*t+1108) (1) (by omega) b3 (by ring)
  have b5 := advance (p := 1296*t+2799) (2) (by omega) b4 (by ring)
  have b6 := advance (p := 1296*t^2+4608*t+3907) (t+1) (by omega) b5 (by ring)
  have b7 := advance (p := 1296*t^2+5904*t+6706) (1) (by omega) b6 (by ring)
  have b8 := advance (p := 5184*t^2+22320*t+24025) (3) (by omega) b7 (by ring)
  have b9 := advance (p := 11664*t^2+50544*t+54756) (2) (by omega) b8 (by ring)
  have hb : cfLen ((108*t+234)^2) ((72*t+155)^2) = 10 := by
    rw [show (108*t+234)^2 = 11664*t^2+50544*t+54756 by ring, show (72*t+155)^2 = 5184*t^2+22320*t+24025 by ring]
    exact b9.2.2.2
  have hg : Nat.gcd (108*t+234) (72*t+155) = 1 := by
    exact a4.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

lemma family2 (t : ℕ) :
    1 ≤ (54*t+77) ∧ (54*t+77) ≤ (54*t+80) ∧ Nat.gcd (54*t+80) (54*t+77) = 1 ∧
    cfLen ((54*t+80) ^ 2) ((54*t+77) ^ 2) = 2 * cfLen (54*t+80) (54*t+77) := by
  have a0 := terminal (2) (by omega)
  have a1 := advance (p := 3) (1) (by omega) a0 (by ring)
  have a2 := advance (p := 54*t+77) (18*t+25) (by omega) a1 (by ring)
  have a3 := advance (p := 54*t+80) (1) (by omega) a2 (by ring)
  have ha : cfLen (54*t+80) (54*t+77) = 4 := by
    exact a3.2.2.2
  have b0 := terminal (27) (by omega)
  have b1 := advance (p := 27*t+28) (t+1) (by omega) b0 (by ring)
  have b2 := advance (p := 54*t+83) (2) (by omega) b1 (by ring)
  have b3 := advance (p := 135*t+194) (2) (by omega) b2 (by ring)
  have b4 := advance (p := 189*t+277) (1) (by omega) b3 (by ring)
  have b5 := advance (p := 324*t+471) (1) (by omega) b4 (by ring)
  have b6 := advance (p := 2916*t^2+8316*t+5929) (9*t+12) (by omega) b5 (by ring)
  have b7 := advance (p := 2916*t^2+8640*t+6400) (1) (by omega) b6 (by ring)
  have hb : cfLen ((54*t+80)^2) ((54*t+77)^2) = 8 := by
    rw [show (54*t+80)^2 = 2916*t^2+8640*t+6400 by ring, show (54*t+77)^2 = 2916*t^2+8316*t+5929 by ring]
    exact b7.2.2.2
  have hg : Nat.gcd (54*t+80) (54*t+77) = 1 := by
    exact a3.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

lemma family3 (t : ℕ) :
    1 ≤ (18*t+41) ∧ (18*t+41) ≤ (54*t+120) ∧ Nat.gcd (54*t+120) (18*t+41) = 1 ∧
    cfLen ((54*t+120) ^ 2) ((18*t+41) ^ 2) = 2 * cfLen (54*t+120) (18*t+41) := by
  have a0 := terminal (2) (by omega)
  have a1 := advance (p := 3) (1) (by omega) a0 (by ring)
  have a2 := advance (p := 18*t+38) (6*t+12) (by omega) a1 (by ring)
  have a3 := advance (p := 18*t+41) (1) (by omega) a2 (by ring)
  have a4 := advance (p := 54*t+120) (2) (by omega) a3 (by ring)
  have ha : cfLen (54*t+120) (18*t+41) = 5 := by
    exact a4.2.2.2
  have b0 := terminal (8) (by omega)
  have b1 := advance (p := 9) (1) (by omega) b0 (by ring)
  have b2 := advance (p := 9*t+17) (t+1) (by omega) b1 (by ring)
  have b3 := advance (p := 18*t+43) (2) (by omega) b2 (by ring)
  have b4 := advance (p := 27*t+60) (1) (by omega) b3 (by ring)
  have b5 := advance (p := 99*t+223) (3) (by omega) b4 (by ring)
  have b6 := advance (p := 324*t+729) (3) (by omega) b5 (by ring)
  have b7 := advance (p := 324*t^2+1152*t+952) (t+1) (by omega) b6 (by ring)
  have b8 := advance (p := 324*t^2+1476*t+1681) (1) (by omega) b7 (by ring)
  have b9 := advance (p := 2916*t^2+12960*t+14400) (8) (by omega) b8 (by ring)
  have hb : cfLen ((54*t+120)^2) ((18*t+41)^2) = 10 := by
    rw [show (54*t+120)^2 = 2916*t^2+12960*t+14400 by ring, show (18*t+41)^2 = 324*t^2+1476*t+1681 by ring]
    exact b9.2.2.2
  have hg : Nat.gcd (54*t+120) (18*t+41) = 1 := by
    exact a4.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

lemma family4 (t : ℕ) :
    1 ≤ (18*t+29) ∧ (18*t+29) ≤ (54*t+90) ∧ Nat.gcd (54*t+90) (18*t+29) = 1 ∧
    cfLen ((54*t+90) ^ 2) ((18*t+29) ^ 2) = 2 * cfLen (54*t+90) (18*t+29) := by
  have a0 := terminal (2) (by omega)
  have a1 := advance (p := 3) (1) (by omega) a0 (by ring)
  have a2 := advance (p := 18*t+29) (6*t+9) (by omega) a1 (by ring)
  have a3 := advance (p := 54*t+90) (3) (by omega) a2 (by ring)
  have ha : cfLen (54*t+90) (18*t+29) = 4 := by
    exact a3.2.2.2
  have b0 := terminal (3) (by omega)
  have b1 := advance (p := 27*t+43) (9*t+14) (by omega) b0 (by ring)
  have b2 := advance (p := 54*t+89) (2) (by omega) b1 (by ring)
  have b3 := advance (p := 135*t+221) (2) (by omega) b2 (by ring)
  have b4 := advance (p := 189*t+310) (1) (by omega) b3 (by ring)
  have b5 := advance (p := 324*t+531) (1) (by omega) b4 (by ring)
  have b6 := advance (p := 324*t^2+1044*t+841) (t+1) (by omega) b5 (by ring)
  have b7 := advance (p := 2916*t^2+9720*t+8100) (9) (by omega) b6 (by ring)
  have hb : cfLen ((54*t+90)^2) ((18*t+29)^2) = 8 := by
    rw [show (54*t+90)^2 = 2916*t^2+9720*t+8100 by ring, show (18*t+29)^2 = 324*t^2+1044*t+841 by ring]
    exact b7.2.2.2
  have hg : Nat.gcd (54*t+90) (18*t+29) = 1 := by
    exact a3.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

lemma family5 (t : ℕ) :
    1 ≤ (18*t+37) ∧ (18*t+37) ≤ (54*t+114) ∧ Nat.gcd (54*t+114) (18*t+37) = 1 ∧
    cfLen ((54*t+114) ^ 2) ((18*t+37) ^ 2) = 2 * cfLen (54*t+114) (18*t+37) := by
  have a0 := terminal (3) (by omega)
  have a1 := advance (p := 18*t+37) (6*t+12) (by omega) a0 (by ring)
  have a2 := advance (p := 54*t+114) (3) (by omega) a1 (by ring)
  have ha : cfLen (54*t+114) (18*t+37) = 3 := by
    exact a2.2.2.2
  have b0 := terminal (9) (by omega)
  have b1 := advance (p := 9*t+10) (t+1) (by omega) b0 (by ring)
  have b2 := advance (p := 9*t+19) (1) (by omega) b1 (by ring)
  have b3 := advance (p := 324*t+675) (35) (by omega) b2 (by ring)
  have b4 := advance (p := 324*t^2+1332*t+1369) (t+2) (by omega) b3 (by ring)
  have b5 := advance (p := 2916*t^2+12312*t+12996) (9) (by omega) b4 (by ring)
  have hb : cfLen ((54*t+114)^2) ((18*t+37)^2) = 6 := by
    rw [show (54*t+114)^2 = 2916*t^2+12312*t+12996 by ring, show (18*t+37)^2 = 324*t^2+1332*t+1369 by ring]
    exact b5.2.2.2
  have hg : Nat.gcd (54*t+114) (18*t+37) = 1 := by
    exact a2.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

lemma family6 (t : ℕ) :
    1 ≤ (72*t+163) ∧ (72*t+163) ≤ (108*t+246) ∧ Nat.gcd (108*t+246) (72*t+163) = 1 ∧
    cfLen ((108*t+246) ^ 2) ((72*t+163) ^ 2) = 2 * cfLen (108*t+246) (72*t+163) := by
  have a0 := terminal (2) (by omega)
  have a1 := advance (p := 3) (1) (by omega) a0 (by ring)
  have a2 := advance (p := 36*t+80) (12*t+26) (by omega) a1 (by ring)
  have a3 := advance (p := 36*t+83) (1) (by omega) a2 (by ring)
  have a4 := advance (p := 72*t+163) (1) (by omega) a3 (by ring)
  have a5 := advance (p := 108*t+246) (1) (by omega) a4 (by ring)
  have ha : cfLen (108*t+246) (72*t+163) = 6 := by
    exact a5.2.2.2
  have b0 := terminal (2) (by omega)
  have b1 := advance (p := 7) (3) (by omega) b0 (by ring)
  have b2 := advance (p := 9) (1) (by omega) b1 (by ring)
  have b3 := advance (p := 9*t+16) (t+1) (by omega) b2 (by ring)
  have b4 := advance (p := 18*t+41) (2) (by omega) b3 (by ring)
  have b5 := advance (p := 639*t+1451) (35) (by omega) b4 (by ring)
  have b6 := advance (p := 657*t+1492) (1) (by omega) b5 (by ring)
  have b7 := advance (p := 1296*t+2943) (1) (by omega) b6 (by ring)
  have b8 := advance (p := 1296*t^2+4896*t+4435) (t+1) (by omega) b7 (by ring)
  have b9 := advance (p := 1296*t^2+6192*t+7378) (1) (by omega) b8 (by ring)
  have b10 := advance (p := 5184*t^2+23472*t+26569) (3) (by omega) b9 (by ring)
  have b11 := advance (p := 11664*t^2+53136*t+60516) (2) (by omega) b10 (by ring)
  have hb : cfLen ((108*t+246)^2) ((72*t+163)^2) = 12 := by
    rw [show (108*t+246)^2 = 11664*t^2+53136*t+60516 by ring, show (72*t+163)^2 = 5184*t^2+23472*t+26569 by ring]
    exact b11.2.2.2
  have hg : Nat.gcd (108*t+246) (72*t+163) = 1 := by
    exact a5.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

lemma family7 (t : ℕ) :
    1 ≤ (72*t+139) ∧ (72*t+139) ≤ (108*t+210) ∧ Nat.gcd (108*t+210) (72*t+139) = 1 ∧
    cfLen ((108*t+210) ^ 2) ((72*t+139) ^ 2) = 2 * cfLen (108*t+210) (72*t+139) := by
  have a0 := terminal (2) (by omega)
  have a1 := advance (p := 3) (1) (by omega) a0 (by ring)
  have a2 := advance (p := 36*t+68) (12*t+22) (by omega) a1 (by ring)
  have a3 := advance (p := 36*t+71) (1) (by omega) a2 (by ring)
  have a4 := advance (p := 72*t+139) (1) (by omega) a3 (by ring)
  have a5 := advance (p := 108*t+210) (1) (by omega) a4 (by ring)
  have ha : cfLen (108*t+210) (72*t+139) = 6 := by
    exact a5.2.2.2
  have b0 := terminal (2) (by omega)
  have b1 := advance (p := 7) (3) (by omega) b0 (by ring)
  have b2 := advance (p := 9) (1) (by omega) b1 (by ring)
  have b3 := advance (p := 9*t+16) (t+1) (by omega) b2 (by ring)
  have b4 := advance (p := 54*t+105) (6) (by omega) b3 (by ring)
  have b5 := advance (p := 171*t+331) (3) (by omega) b4 (by ring)
  have b6 := advance (p := 225*t+436) (1) (by omega) b5 (by ring)
  have b7 := advance (p := 1296*t+2511) (5) (by omega) b6 (by ring)
  have b8 := advance (p := 1296*t^2+4032*t+2947) (t+1) (by omega) b7 (by ring)
  have b9 := advance (p := 1296*t^2+5328*t+5458) (1) (by omega) b8 (by ring)
  have b10 := advance (p := 5184*t^2+20016*t+19321) (3) (by omega) b9 (by ring)
  have b11 := advance (p := 11664*t^2+45360*t+44100) (2) (by omega) b10 (by ring)
  have hb : cfLen ((108*t+210)^2) ((72*t+139)^2) = 12 := by
    rw [show (108*t+210)^2 = 11664*t^2+45360*t+44100 by ring, show (72*t+139)^2 = 5184*t^2+20016*t+19321 by ring]
    exact b11.2.2.2
  have hg : Nat.gcd (108*t+210) (72*t+139) = 1 := by
    exact a5.2.2.1
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

end OMA.A336344SevenFamilies

open OMA.A336344SevenFamilies

theorem OMA.solution : OMA.R_oeis_a336344_R2.H1 := by
  intro n hn hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · by_cases hs126 : n = 126
    · subst n
      exact ⟨47, by decide +kernel⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = 108*t+234 := ⟨(n-234)/108, by omega⟩
    exact ⟨72*t+155, family1 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+80 := ⟨(n-80)/54, by omega⟩
    exact ⟨54*t+77, family2 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+120 := ⟨(n-120)/54, by omega⟩
    exact ⟨18*t+41, family3 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+90 := ⟨(n-90)/54, by omega⟩
    exact ⟨18*t+29, family4 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+114 := ⟨(n-114)/54, by omega⟩
    exact ⟨18*t+37, family5 t⟩
  · by_cases hs138 : n = 138
    · subst n
      exact ⟨29, by decide +kernel⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = 108*t+246 := ⟨(n-246)/108, by omega⟩
    exact ⟨72*t+163, family6 t⟩
  · by_cases hs102 : n = 102
    · subst n
      exact ⟨29, by decide +kernel⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = 108*t+210 := ⟨(n-210)/108, by omega⟩
    exact ⟨72*t+139, family7 t⟩
