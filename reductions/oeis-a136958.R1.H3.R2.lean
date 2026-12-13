import OMAReductions.R_oeis_a136958_R1

/-!
# A136958, suffix 48. A two-sided restriction on a least solution

For the lower t digits b of the root, call the integer part of b² / 10^t
the carry. In a least solution every proper carry at width at least two
must contain a forbidden digit. The two digits immediately across the cut
also rule out fifteen residue classes of the carry, independently of t.
At the other end only six three-digit prefixes can survive. The last
question concerns the upper square block of a root passing both tests.

The descent strengthens the size bound in desk note 565958 by @thehalvo.
-/

namespace OMA.R_oeis_a136958_R1_H3_R2

open OMA.S_oeis_a136958

/-- Every two-digit window across a cut imposes the same carry sieve. -/
def H1 : Prop := ∀ k t : ℕ, IsTerm k → k % 100 = 48 → 2 ≤ t →
    (k % 10 ^ t) ^ 2 / 10 ^ t % 100 ∉ ([1, 11, 17, 21, 31, 33, 41, 42, 45, 49, 51, 61, 71, 81, 91] : List ℕ)

/-- P is the first three digits. Z is the square truncated at twice the cut. -/
def H2 : Prop := ∀ P Z : ℕ, 100 ≤ P → P < 1000 →
    UsesDigits0478 P → UsesDigits0478 Z → P ^ 2 ≤ Z → Z < (P + 1) ^ 2 →
    P ∈ ([840, 877, 878, 880, 887, 888] : List ℕ)

/-- It remains to force a bad digit in the high square block.
The lower block is tested only up to the length of the root. -/
def H3 : Prop := ∀ k w : ℕ, k / 10 ^ w ∈ ([840, 877, 878, 880, 887, 888] : List ℕ) →
    k % 100 = 48 → UsesDigits0478 k →
    (∀ t : ℕ, 2 ≤ t → 10 ^ t ≤ k →
      let c := (k % 10 ^ t) ^ 2 / 10 ^ t
      ¬ UsesDigits0478 c ∧ c % 100 ∉ ([1, 11, 17, 21, 31, 33, 41, 42, 45, 49, 51, 61, 71, 81, 91] : List ℕ)) →
    UsesDigits0478 (k ^ 2 % 10 ^ (w + 3)) →
    ¬ UsesDigits0478 (k ^ 2 / 10 ^ (w + 3))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a136958.R1.H2.R1.lean#L45-L62 (via LTS Wiki)
lemma split_digits {a b t : ℕ} (hb : b < 10 ^ t)
    (h : UsesDigits0478 (b + 10 ^ t * a)) : UsesDigits0478 b ∧ UsesDigits0478 a := by
  by_cases ha : a = 0
  · subst a
    exact ⟨by simpa using h, by simp [UsesDigits0478]⟩
  have size := (Nat.digits_length_le_iff (by decide : 1 < 10) b).2 hb
  have eqn := Nat.digits_append_zeroes_append_digits (b := 10) (k := t - (Nat.digits 10 b).length)
    (m := a) (n := b) (by decide) (Nat.pos_of_ne_zero ha)
  rw [Nat.add_sub_of_le size] at eqn
  constructor
  · intro d hd
    apply h d
    rw [← eqn]
    simp [hd]
  · intro d hd
    apply h d
    rw [← eqn]
    simp [hd]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/oeis-a136958.R1.H2.R1.lean#L64-L67 (via LTS Wiki)
lemma parts {a : ℕ} (ha : UsesDigits0478 a) (t : ℕ) :
    UsesDigits0478 (a % 10 ^ t) ∧ UsesDigits0478 (a / 10 ^ t) := by
  apply split_digits (Nat.mod_lt _ (by positivity))
  simpa only [Nat.mod_add_div] using ha

/-- Reassemble the two digit blocks, including any internal zeros. -/
lemma join_blocks {n t : ℕ} (hl : UsesDigits0478 (n % 10 ^ t))
    (hh : UsesDigits0478 (n / 10 ^ t)) : UsesDigits0478 n := by
  induction t generalizing n with
  | zero => simpa using hh
  | succ t ih =>
    by_cases hn : n = 0
    · simp [hn, UsesDigits0478]
    have e : n % 10 ^ (t + 1) / 10 = n / 10 % 10 ^ t := by
      rw [pow_succ, Nat.mod_mul_left_div_self]
    have e' : n / 10 ^ (t + 1) = n / 10 / 10 ^ t := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [e'] at hh
    have htail : UsesDigits0478 (n / 10 % 10 ^ t) := by
      rw [← e]
      simpa using (parts hl 1).2
    intro d hd
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn] at hd
    rcases List.mem_cons.mp hd with hd | hd
    · rw [hd]
      have hlower : n % 10 ^ (t + 1) % 10 = n % 10 := by
        rw [pow_succ, Nat.mod_mul_left_mod]
      by_cases hzero : n % 10 ^ (t + 1) = 0
      · rw [hzero] at hlower
        exact Or.inl hlower.symm
      · rw [← hlower]
        exact OMA.R_oeis_a136958_R1.uses_last _ (Nat.pos_of_ne_zero hzero) hl
    · exact ih htail hh d hd

lemma scale_exists (k : ℕ) (hk : 100 ≤ k) :
    ∃ w : ℕ, 100 * 10 ^ w ≤ k ∧ k < 1000 * 10 ^ w := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 1000
    · exact ⟨0, by simpa using hk, by simpa using h⟩
    obtain ⟨w, hw, hw'⟩ := ih (k / 10) (by omega) (by omega)
    refine ⟨w + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

lemma square_window (k q : ℕ) (hq : 0 < q) :
    (k / q) ^ 2 ≤ k ^ 2 / (q * q) ∧ k ^ 2 / (q * q) < (k / q + 1) ^ 2 := by
  have lo : k / q * q ≤ k := Nat.div_mul_le_self k q
  have hi : k < (k / q + 1) * q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (k / q))
  constructor
  · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hq hq)).mpr
    calc
      (k / q) ^ 2 * (q * q) = (k / q * q) ^ 2 := by ring
      _ ≤ k ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul lo lo
  · apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hq)).mpr
    calc
      k ^ 2 < ((k / q + 1) * q) ^ 2 := by
        rw [pow_two, pow_two]
        exact Nat.mul_self_lt_mul_self hi
      _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a136958_R1.H3 := by
  intro hs hp he k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hend
    have hsize : 100 ≤ k := by
      by_contra! hk'
      rw [Nat.mod_eq_of_lt hk'] at hend
      subst k
      have hbad := hk.2 2 (by decide +kernel)
      omega
    obtain ⟨w, hw, hw'⟩ := scale_exists k hsize
    have hq : 0 < (10 : ℕ) ^ w := by positivity
    have hz := (parts hk.2 (w + w)).2
    rw [pow_add] at hz
    obtain ⟨lo, hi⟩ := square_window k (10 ^ w) hq
    have hpre := hp (k / 10 ^ w) (k ^ 2 / (10 ^ w * 10 ^ w)) ((Nat.le_div_iff_mul_le hq).mpr hw)
      ((Nat.div_lt_iff_lt_mul hq).mpr hw') (parts hk.1 w).2 hz lo hi
    have hblocks := parts hk.2 (w + 3)
    refine he k w hpre hend hk.1 ?_ hblocks.1 hblocks.2
    intro t ht hle
    refine ⟨?_, hs k t hk hend ht⟩
    intro hgood
    have hlow := (parts hk.2 t).1
    rw [Nat.pow_mod k 2 (10 ^ t)] at hlow
    have hlast : k % 10 ^ t % 100 = 48 :=
      (Nat.mod_mod_of_dvd k (show 100 ∣ 10 ^ t from pow_dvd_pow 10 ht)).trans hend
    exact ih _ ((Nat.mod_lt _ (by positivity)).trans_le hle)
      ⟨(parts hk.1 t).1, join_blocks hlow hgood⟩ hlast

end OMA.R_oeis_a136958_R1_H3_R2
