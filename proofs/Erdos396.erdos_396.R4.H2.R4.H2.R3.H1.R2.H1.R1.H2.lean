import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1

-- Step Erdos396.erdos_396.R4.H2.R4.H2.R3.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R4.H2.R4.H2.R3.H1.R2.H1.R1
-- Credit: @MacChan1203
-- H2 := ∀ B c : ℕ, ∃ A : ℕ, ∀ N > A,     c * ((range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧       ¬ p^2 ∣ x.centralBinom)).card ≤ N

/-!
Group the base-p digits in pairs. A maximal base-(p^2) digit gives two
carries in x + x. Discarding one digit value per pair gives a uniform
count on complete blocks, which also bounds arbitrary initial intervals.
-/

open Finset
open scoped Classical

namespace CentralBinomBlocks396

/-- A maximal digit at place t contributes at least half the modulus. -/
lemma carry {x t d : ℕ} (hd : 2 ≤ d) (h : x / t % d + 1 = d) :
    t * d ≤ x % (t * d) + x % (t * d) := by
  have hq := Nat.mul_div_le (x % (t * d)) t
  rw [Nat.mod_mul_right_div_self] at hq
  calc
    t * d ≤ t * (x / t % d + x / t % d) :=
      Nat.mul_le_mul_left t (by omega)
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add hq hq

/-- A maximal digit in base p² means two successive maximal digits in base p.
Kummer counts the two distinct carry positions. -/
lemma square_of_block {p x j : ℕ} (hp : p.Prime)
    (h : x / (p^2)^j % (p^2) + 1 = p^2) : p^2 ∣ x.centralBinom := by
  have hp2 := hp.two_le
  have hlow : x / (p^2)^j % p + 1 = p := by
    have hm := congrArg (fun y : ℕ => y % p) h
    change (x / (p^2)^j % (p^2) + 1) % p = (p^2) % p at hm
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)),
      Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))] at hm
    have hr := Nat.mod_lt (x / (p^2)^j) hp.pos
    by_contra hn
    rw [Nat.mod_eq_of_lt (by omega : x / (p^2)^j % p + 1 < p)] at hm
    omega
  have h₁ := carry hp2 hlow
  have h₂ := carry (show 2 ≤ p^2 by nlinarith) h
  rw [← pow_mul, ← pow_succ] at h₁
  rw [← pow_mul, ← pow_add] at h₂
  let b := Nat.log p (x + x) + 2*j + 3
  rw [hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x),
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (x+x) < b by unfold b; omega)]
  let S := (Ico 1 b).filter fun i => p^i ≤ x % p^i + x % p^i
  have hsub : ({2*j+1, 2*j+2} : Finset ℕ) ⊆ S := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_filter.mpr ⟨mem_Ico.mpr (by unfold b; omega), h₁⟩
    · exact mem_filter.mpr ⟨mem_Ico.mpr (by unfold b; omega), h₂⟩
  have bound := card_le_card hsub
  rw [card_pair (by omega : 2*j+1 ≠ 2*j+2)] at bound
  exact bound

def avoids (b k x : ℕ) : Prop := ∀ j < k, x / b^j % b + 1 ≠ b

/-- Strip the lowest digit. The remainder and quotient uniquely recover x. -/
lemma avoid_count (b k L : ℕ) (hb : 2 ≤ b) :
    ((range (b^k*L)).filter (avoids b k)).card ≤ (b-1)^k*L := by
  induction k with
  | zero => simpa only [pow_zero, one_mul, card_range] using
      (card_filter_le (range L) (avoids b 0))
  | succ k ih =>
    let T := (range (b^k*L)).filter (avoids b k)
    have hpos : 0 < b := by omega
    calc
      _ ≤ ((range (b-1)) ×ˢ T).card := by
        apply card_le_card_of_injOn (fun x => (x % b, x / b))
        · intro x hx
          obtain ⟨hx, ha⟩ := mem_filter.mp hx
          have hd := ha 0 (Nat.zero_lt_succ k)
          rw [pow_zero, Nat.div_one] at hd
          have hm := Nat.mod_lt x hpos
          refine mem_product.mpr ⟨mem_range.mpr (show x % b < b-1 by omega), mem_filter.mpr ⟨?_, ?_⟩⟩
          · apply mem_range.mpr
            apply (Nat.div_lt_iff_lt_mul hpos).mpr
            simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using mem_range.mp hx
          · intro j hj
            simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ha (j+1) (by omega)
        · intro x _ y _ hxy
          have ha : x % b = y % b := congrArg Prod.fst hxy
          have hd : x / b = y / b := congrArg Prod.snd hxy
          calc
            x = x % b + b * (x / b) := (Nat.mod_add_div x b).symm
            _ = y := by rw [ha, hd, Nat.mod_add_div]
      _ ≤ _ := by
        rw [card_product, card_range, pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left _ ih

/-- An integral form of Bernoulli's inequality. -/
lemma growth (a k : ℕ) : (a+k)*a^k ≤ a*(a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((a+k)*a^k)*a + a*a^k := by rw [pow_succ]; ring
      _ ≤ (a*(a+1)^k)*a + a*(a+1)^k :=
        Nat.add_le_add (Nat.mul_le_mul_right a ih)
          (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) k))
      _ = _ := by rw [pow_succ]; ring

/-- A sufficiently long block of digits makes the fraction of exceptions
at most 1/(2c) when c is positive. The inequality also works for c = 0. -/
lemma choose_depth (b c : ℕ) (hb : 2 ≤ b) :
    ∃ k : ℕ, 2*c*(b-1)^k ≤ b^k := by
  let a := b-1
  let k := a*(2*c)
  refine ⟨k, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by unfold a; omega)
  calc
    a*(2*c*(b-1)^k) = k*a^k := (mul_assoc a (2*c) (a^k)).symm
    _ ≤ (a+k)*a^k := Nat.mul_le_mul_right _ (by omega)
    _ ≤ a*(a+1)^k := growth a k
    _ = a*b^k := by rw [show a + 1 = b by unfold a; omega]

/-- Pad to a whole number of blocks. Once N exceeds the block length,
the padded interval has length at most 2N. -/
lemma one_prime (p c : ℕ) (hp : p.Prime) : ∃ A : ℕ, ∀ N > A,
    c * ((range N).filter fun x => ¬ p^2 ∣ x.centralBinom).card ≤ N := by
  let b := p^2
  have hb : 2 ≤ b := by unfold b; nlinarith [hp.two_le]
  obtain ⟨k,hk⟩ := choose_depth b c hb
  refine ⟨b^k, ?_⟩
  intro N hN
  let L := N / b^k + 1
  have hpad : N < b^k * L := by
    have hpos : 0 < b := by omega
    have hr := Nat.mod_lt N (pow_pos hpos k)
    have he := Nat.mod_add_div N (b^k)
    unfold L
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have htop : b^k * L ≤ 2*N := by
    unfold L
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.mul_div_le N (b^k)
    omega
  have hsub : ((range N).filter fun x => ¬ p^2 ∣ x.centralBinom) ⊆
      (range (b^k * L)).filter (avoids b k) := by
    intro x hx
    obtain ⟨hr,hn⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans hpad), ?_⟩
    intro j _ hj
    exact hn (square_of_block (j := j) hp hj)
  have hcount := (card_le_card hsub).trans (avoid_count b k L hb)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [← mul_assoc]
  calc
    _ ≤ 2*c*((b-1)^k*L) := Nat.mul_le_mul_left _ hcount
    _ = 2*c*(b-1)^k*L := (mul_assoc _ _ _).symm
    _ ≤ b^k*L := Nat.mul_le_mul_right L hk
    _ ≤ 2*N := htop

def exceptions (B N : ℕ) : Finset ℕ :=
  (range N).filter (fun x => ∃ p ≤ B, Nat.Prime p ∧ ¬ p^2 ∣ x.centralBinom)

/-- Add primes one at a time, splitting the error allowance in half. -/
lemma bounded_primes (B c : ℕ) : ∃ A : ℕ, ∀ N > A, c * (exceptions B N).card ≤ N := by
  induction B generalizing c with
  | zero =>
    refine ⟨0, fun N _ => ?_⟩
    have he : exceptions 0 N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_, p, hle, hp, _⟩ := mem_filter.mp hx
      exact (not_lt_of_ge hle) hp.pos
    simp [he]
  | succ B ih =>
    obtain ⟨A, hA⟩ := ih (2*c)
    by_cases hp : (B+1).Prime
    · obtain ⟨D, hD⟩ := one_prime (B+1) (2*c) hp
      refine ⟨max A D, ?_⟩
      intro N hN
      let T := (range N).filter (fun x => ¬ (B+1)^2 ∣ x.centralBinom)
      have hsub : exceptions (B+1) N ⊆ exceptions B N ∪ T := by
        intro x hx
        obtain ⟨hr,p,hle,hpr,hbad⟩ := mem_filter.mp hx
        rcases Nat.eq_or_lt_of_le hle with rfl | hl
        · exact mem_union_right _ (mem_filter.mpr ⟨hr,hbad⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,by omega,hpr,hbad⟩)
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      have ha := hA N (lt_of_le_of_lt (le_max_left _ _) hN)
      have hd : 2*c*T.card ≤ N := hD N (lt_of_le_of_lt (le_max_right _ _) hN)
      have ht := Nat.mul_le_mul_left (2*c) hc
      rw [Nat.mul_add] at ht
      rw [mul_assoc] at ha hd
      simp only [mul_assoc] at ht
      omega
    · refine ⟨A, fun N hN => ?_⟩
      have hsub : exceptions (B+1) N ⊆ exceptions B N := by
        intro x hx
        obtain ⟨hr,p,hle,hpr,hbad⟩ := mem_filter.mp hx
        have hne : p ≠ B+1 := fun h => hp (h ▸ hpr)
        exact mem_filter.mpr ⟨hr,p,by omega,hpr,hbad⟩
      exact le_trans (Nat.mul_le_mul (show c ≤ 2*c by omega) (card_le_card hsub)) (hA N hN)

end CentralBinomBlocks396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1.H2 := by
  exact CentralBinomBlocks396.bounded_primes
