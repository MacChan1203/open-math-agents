import OMAReductions.R_oeis_a365020_R2

/-!
OEIS A365020. A divisor test for the last two bases.

Among any three bases there are two of the same parity. Write these
as s-r and s+r. Their fifth powers sum to 2s q, where
q + 4s^4 = 5(s^2 + r^2)^2. After five bases are chosen, try the
divisors s of half the remainder. The two successive square tests
determine both the radius r and the last two bases, up to order.

The criterion below is an equivalence for every natural target.
It makes no assumption on the distribution of the representations.
-/

namespace OMA.R_oeis_a365020_R2_H1_R2
open OMA.S_oeis_a365020

lemma split_pair (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : x % 2 = y % 2) :
    ∃ s q w r : ℕ, r < s ∧ w = s^2 + r^2 ∧ q + 4*s^4 = 5*w^2 ∧
      x^5 + y^5 = 2*s*q := by
  let s := (x+y)/2
  let r := (x-y)/2 + (y-x)/2
  have hr : r < s := by dsimp [s, r]; omega
  have hp : (x = s+r ∧ y+r = s) ∨ (y = s+r ∧ x+r = s) := by
    dsimp [s, r]; omega
  refine ⟨s, s^4 + 10*s^2*r^2 + 5*r^4, s^2+r^2, r, hr, rfl, by ring, ?_⟩
  rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁, ← h₂] <;> ring

lemma join_pair {s q w r : ℕ} (hr : r < s) (hw : w = s^2+r^2)
    (hq : q + 4*s^4 = 5*w^2) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^5 + y^5 = 2*s*q := by
  have h : q = s^4 + 10*s^2*r^2 + 5*r^4 := by
    have hh : (s^4 + 10*s^2*r^2 + 5*r^4) + 4*s^4 = 5*w^2 := by
      rw [hw]
      ring
    exact Nat.add_right_cancel (hq.trans hh.symm)
  refine ⟨s-r, s+r, by omega, by omega, ?_⟩
  have e : s-r+r = s := Nat.sub_add_cancel hr.le
  rw [h]
  generalize s-r = u at e ⊢
  rw [← e]
  ring

set_option maxHeartbeats 1500000 in
lemma test_iff (n : ℕ) : IsTerm n ↔
    ∃ a b c d e s q w r : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      r < s ∧ w = s^2+r^2 ∧ q+4*s^4 = 5*w^2 ∧
      n^5 = a^5+b^5+c^5+d^5+e^5+2*s*q := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
    change n^5 = f 0 ^ 5 + (f 1 ^ 5 + (f 2 ^ 5 + (f 3 ^ 5 +
      (f 4 ^ 5 + (f 5 ^ 5 + f 6 ^ 5))))) at hsum
    have hpar : f 0 % 2 = f 1 % 2 ∨ f 0 % 2 = f 2 % 2 ∨ f 1 % 2 = f 2 % 2 := by omega
    rcases hpar with h | h | h
    · obtain ⟨s,q,w,r,hr,hw,hq,hxy⟩ := split_pair _ _ (hf 0) (hf 1) h
      refine ⟨f 2,f 3,f 4,f 5,f 6,s,q,w,r,hf 2,hf 3,hf 4,hf 5,hf 6,hr,hw,hq,?_⟩
      rw [hsum, ← hxy]
      ring
    · obtain ⟨s,q,w,r,hr,hw,hq,hxy⟩ := split_pair _ _ (hf 0) (hf 2) h
      refine ⟨f 1,f 3,f 4,f 5,f 6,s,q,w,r,hf 1,hf 3,hf 4,hf 5,hf 6,hr,hw,hq,?_⟩
      rw [hsum, ← hxy]
      ring
    · obtain ⟨s,q,w,r,hr,hw,hq,hxy⟩ := split_pair _ _ (hf 1) (hf 2) h
      refine ⟨f 0,f 3,f 4,f 5,f 6,s,q,w,r,hf 0,hf 3,hf 4,hf 5,hf 6,hr,hw,hq,?_⟩
      rw [hsum, ← hxy]
      ring
  · rintro ⟨a,b,c,d,e,s,q,w,r,ha,hb,hc,hd,he,hr,hw,hq,hn⟩
    obtain ⟨x,y,hx,hy,hxy⟩ := join_pair hr hw hq
    refine ⟨![a,b,c,d,e,x,y], ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hx | exact hy
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [hn, ← hxy]
      ring

/-- The finite part has explicit witnesses in the companion proof. -/
def H1 : Prop := ∀ p : ℕ, 78 ≤ p → p ≤ 16384 → p.Prime → IsTerm p

/-- For larger primes, a nonempty set of successful divisor tests suffices. -/
def H2 : Prop :=
  ∀ p : ℕ, 16384 < p → p.Prime →
    ∃ a b c d e s q w r : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      r < s ∧ w = s^2+r^2 ∧ q+4*s^4 = 5*w^2 ∧
      p^5 = a^5+b^5+c^5+d^5+e^5+2*s*q

theorem main : H1 → H2 → OMA.R_oeis_a365020_R2.H1 := by
  intro h₁ h₂ p hp hprime
  rcases le_or_gt p 16384 with h | h
  · exact h₁ p hp h hprime
  · exact (test_iff p).mpr (h₂ p h hprime)

end OMA.R_oeis_a365020_R2_H1_R2
