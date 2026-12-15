import OMAReductions.R_Erdos1160_erdos_1160_R3

-- Reduction of Erdos1160.erdos_1160.R3.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos1160_erdos_1160_R3_H1_R1

open Erdos1160

/-- A possible route is cancellation of a direct factor of order two
on isomorphism classes of finite groups. -/
def H1 : Prop := ∀ r : ℕ, 0 < r → g r ≤ g (2 * r)

/-- Only the top open half of the range for the odd part is needed.
The exponent a is the full multiplicity of two in the order. -/
def H2 : Prop :=
  ∀ a b q : ℕ, 3619 ≤ a + b → Odd q → 2 ^ b < 2 * q → q < 2 ^ b →
    g (2 ^ a * q) ≤ g (2 ^ (a + b))

/-- Keep the total exponent fixed. An even residual order transfers a
factor of two to the prefix without changing the order. A small odd
residual order stays fixed while the full order doubles. Both moves
consume one unit of the residual exponent. -/
lemma descend (hd : H1) (ht : H2) (b a n : ℕ)
    (hm : 3619 ≤ a + b) (hn : 0 < n) (hu : n ≤ 2 ^ b) :
    g (2 ^ a * n) ≤ g (2 ^ (a + b)) := by
  induction b generalizing a n with
  | zero =>
    rw [pow_zero] at hu
    have he : n = 1 := by omega
    simp [he]
  | succ b ih =>
    have shift : a + (b + 1) = (a + 1) + b := by omega
    have step (k : ℕ) (hk : 0 < k) (hkb : k ≤ 2 ^ b) :
        g (2 ^ (a + 1) * k) ≤ g (2 ^ (a + (b + 1))) := by
      rw [shift]
      exact ih (a + 1) k (by omega) hk hkb
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      rw [pow_succ] at hu
      have eq : 2 ^ a * n = 2 ^ (a + 1) * k := by
        rw [hk, pow_succ]
        ring
      rw [eq]
      exact step k (by omega) (by omega)
    · by_cases small : n ≤ 2 ^ b
      · have h := hd (2 ^ a * n) (by positivity)
        rw [show 2 * (2 ^ a * n) = 2 ^ (a + 1) * n by rw [pow_succ]; ring] at h
        exact h.trans (step n hn small)
      · apply ht a (b + 1) n hm ho
        · rw [pow_succ]
          omega
        · obtain ⟨k, hk⟩ := ho
          rw [pow_succ] at hu ⊢
          omega

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R3.H1 := by
  intro hd ht n m hm hn hu
  simpa only [pow_zero, one_mul, zero_add] using
    (descend hd ht m 0 n (by simpa only [zero_add] using hm) hn hu)

end OMA.R_Erdos1160_erdos_1160_R3_H1_R1
