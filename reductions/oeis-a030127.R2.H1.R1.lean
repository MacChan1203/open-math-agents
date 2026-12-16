import OMAReductions.R_oeis_a030127_R2

-- Reduction oeis-a030127.R2.H1.R1 of step oeis-a030127.R2.H1
-- Credit: @MacChan1203

namespace OMA.R_oeis_a030127_R2_H1_R1

-- The first half, including the midpoint, alternates between 0 and -1.
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → 12 ∣ n → ∀ a : ℕ → ZMod 3,
  (∀ i, i < n → a i = 1) →
  (∀ m, n ≤ m → m ≤ n + n/2 →
    a m = ∑ j ∈ Finset.Icc 1 (n/2), a (m-j) * a (m-n+j)) →
  ∀ j, j ≤ n/2 → a (n+j) = if j % 2 = 1 then -1 else 0

-- With this fixed prefix, only one linear statistic of the tail is needed.
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → 12 ∣ n → ∀ a : ℕ → ZMod 3,
  (∀ i, i < n → a i = 1) →
  (∀ j, j ≤ n/2 → a (n+j) = if j % 2 = 1 then -1 else 0) →
  (∀ m, n + n/2 < m → m < 2*n →
    a m = ∑ j ∈ Finset.Icc 1 (n/2), a (m-j) * a (m-n+j)) →
  (∑ j ∈ Finset.Icc 1 (n/2), if j % 2 = 1 then a (2*n-j) else 0) = 1

theorem main : H1 → H2 → OMA.R_oeis_a030127_R2.H1 := by
  intro first last n hn hd S init step bad
  obtain ⟨z, hz⟩ := bad
  -- Source: https://github.com/lefttosolve2/open-math-agents/pull/162219 (via LTS Wiki)
  have liftS (i : ℕ) : ∃ b : ℤ, i < 2*n → S i = b := by
    by_cases hi : i < 2*n
    · obtain ⟨b, hb⟩ := HannaSomos.Common.integral_before hn init step i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using liftS
  let F (m : ℕ) := ∑ j ∈ Finset.Icc 1 (n/2), b (m-j) * b (m-n+j)
  have num (m : ℕ) (lo : n ≤ m) (hi : m ≤ 2*n) :
      (F m : ℚ) = ∑ j ∈ Finset.Icc 1 (n/2), S (m-j) * S (m-n+j) := by
    unfold F
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hj
    rw [Int.cast_mul, hb (m-j) (by omega), hb (m-n+j) (by omega)]
  let f := Int.castRingHom (ZMod 3)
  let a (i : ℕ) := f (b i)
  have expandF (m : ℕ) :
      f (F m) = ∑ j ∈ Finset.Icc 1 (n/2), a (m-j) * a (m-n+j) := by
    unfold F a
    simp only [map_sum, map_mul]
  have ai (i : ℕ) (hi : i < n) : a i = 1 := by
    have e : (b i : ℚ) = 1 := (hb i (by omega)).symm.trans (init i hi)
    have e' : b i = 1 := by exact_mod_cast e
    change f (b i) = 1
    rw [e', map_one]
  have ar (m : ℕ) (lo : n ≤ m) (hi : m < 2*n) :
      a m = ∑ j ∈ Finset.Icc 1 (n/2), a (m-j) * a (m-n+j) := by
    have e : (b m : ℚ) = (F m : ℚ) := by
      rw [← hb m hi, step m lo, init (m-n) (by omega), div_one, num m lo hi.le]
    have e' : b m = F m := by exact_mod_cast e
    exact (congrArg f e').trans (expandF m)
  have pref := first n hn hd a ai (fun m lo hi => ar m lo (by omega))
  have tailSum := last n hn hd a ai pref (fun m lo hi => ar m (by omega) hi)
  have zero : a n = 0 := by simpa using pref 0 (Nat.zero_le _)
  have eq := step (2*n) (by omega)
  rw [← num (2*n) (by omega) le_rfl, show 2*n-n = n by omega, hz] at eq
  have prod := (eq_div_iff (HannaSomos.Common.positive hn init step n).ne').mp eq
  rw [hb n (by omega)] at prod
  have integral : z * b n = F (2*n) := by exact_mod_cast prod
  have vanish : f (F (2*n)) = 0 := by
    rw [← integral, map_mul, show f (b n) = 0 from zero, mul_zero]
  have neg : f (F (2*n)) = -(1 : ZMod 3) := by
    rw [expandF, ← tailSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show 2*n-n = n by omega, pref j (Finset.mem_Icc.mp hj).2]
    by_cases h : j % 2 = 1 <;> simp [h]
  exact one_ne_zero (neg_eq_zero.mp (neg.symm.trans vanish))

end OMA.R_oeis_a030127_R2_H1_R1
