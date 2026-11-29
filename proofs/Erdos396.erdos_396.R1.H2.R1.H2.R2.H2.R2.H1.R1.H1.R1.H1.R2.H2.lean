import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Prime reciprocals from the square root of X to 3X

For all sufficiently large X, four times the sum of the integer quotients
w / p over the primes in this band is at most three times w, uniformly in w.

The upper bound for the logarithmically weighted prime sum and the monotonicity
of Hm are adapted from @sebastianbachmaier's accepted proof for Erdős 1141,
https://github.com/lefttosolve2/open-math-agents/pull/1431 (Apache 2.0).
The proof below combines these estimates with a lower factorial estimate.
Comparing Hm at the two endpoints gives the required bound of 3/4.

For the classical asymptotic with limiting constant log 2, see the explicit
prime form of Mertens' second theorem, Corollary 7.1.13, at
https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/explicit-chapter.html
-/

namespace Erdos396PrimeReciprocalBand

open Real Finset

noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
noncomputable def Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - 1 / (p:ℝ))
noncomputable def cM : ℝ := 2 * Real.log 2 - 1 + 1 / 12
noncomputable def Hm (n : ℕ) : ℝ :=
  Lm n - Real.log (Real.log n) + (Real.log n + cM - Sm n) / Real.log n + 1 / n

lemma filter_succ (n : ℕ) : (range (n + 2)).filter Nat.Prime =
    if (n+1).Prime then insert (n+1) ((range (n+1)).filter Nat.Prime)
    else (range (n+1)).filter Nat.Prime := by
  rw [Finset.range_add_one, Finset.filter_insert]

lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n+1)).filter Nat.Prime := by simp

lemma Sm_succ (n : ℕ) : Sm (n+1) = Sm n +
    (if (n+1).Prime then Real.log ((n:ℝ)+1) / ((n:ℝ)+1) else 0) := by
  unfold Sm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Lm_succ (n : ℕ) : Lm (n+1) = Lm n +
    (if (n+1).Prime then -Real.log (1 - 1 / ((n:ℝ)+1)) else 0) := by
  unfold Lm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma log_fact_le (t : ℕ) (ht : 1 ≤ t) :
    Real.log (t.factorial) ≤ ((t:ℝ)+1) * Real.log t - t + 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((t:ℝ)+1)/t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 ≤ ((t:ℝ)+1) * (Real.log (t+1) - Real.log t) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    push_cast
    nlinarith

lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma theta_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, Real.log p ≤ 2 * Real.log 2 * t := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range] at h
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [this] at h
  linarith

lemma log_aux (t : ℝ) (ht : 64 ≤ t) : Real.log t + 1 ≤ t / 12 := by
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (x := t / 64) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), h64] at h1
  have := Real.log_two_lt_d9
  linarith

lemma mertens1 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ Real.log t + cM := by
  have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter Nat.Prime,
      (((t / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    unfold Sm
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ t hpp.pos
    have hle : (t:ℝ) ≤ p * (((t / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (t:ℝ) / p ≤ ((t / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := Real.log_natCast_nonneg p
    calc (t:ℝ) * (Real.log p / p) = ((t:ℝ) / p) * Real.log p := by ring
      _ ≤ (((t / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le t
  have h3 := theta_le t
  have h4 := log_fact_le t (by omega)
  have h5 := log_aux t htr
  have htp : (0:ℝ) < t := by linarith
  have key : (t:ℝ) * Sm t ≤ t * (Real.log t + cM) := by
    unfold cM; nlinarith
  exact le_of_mul_le_mul_left key htp

lemma key_ineq (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
    u / b - Real.log b ≤ u / a - Real.log a := by
  have hb : 0 < b := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
  have e2 : 1 - a / b = (b - a) / b := by field_simp
  have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have : 0 < b - a := by linarith
    have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
    nlinarith
  linarith

lemma H_step (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
  have hS := mertens1 m hm
  have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < Real.log m := Real.log_pos (by linarith)
  have hab : Real.log m < Real.log ((m:ℝ)+1) := Real.log_lt_log (by linarith) (by linarith)
  have hb : 0 < Real.log ((m:ℝ)+1) := by linarith
  have K := key_ineq _ _ (cM - Sm m) ha hab (by linarith)
  have hD : -Real.log (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
    have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
    have := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1) / m) (by positivity)
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hinv : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hinv0 : 0 ≤ 1 / ((m:ℝ)+1) := by positivity
  have ea : (Real.log m + cM - Sm m) / Real.log m = 1 + (cM - Sm m) / Real.log m := by
    field_simp; ring
  unfold Hm
  rw [Lm_succ, Sm_succ]
  push_cast
  rw [ea]
  split_ifs
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + Real.log ((m:ℝ)+1) / ((m:ℝ)+1)))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) - 1 / ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + 0))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith


/-- The exponent of each prime in a factorial gives a lower estimate for Sm. -/
lemma mertens_lower (n : ℕ) (hn : 2 ≤ n) : Real.log n - 10101 ≤ (101/100 : ℝ) * Sm n := by
  classical
  let P := (range (n+1)).filter Nat.Prime
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have inc : n.factorial.factorization.support ⊆ P := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp.1).mp hp.2.1)),hp.1⟩
  have hlog : Real.log n.factorial = ∑ p ∈ P, (n.factorial.factorization p : ℝ)*Real.log p := by
    rw [Real.log_nat_eq_sum_factorization,Finsupp.sum]
    apply Finset.sum_subset inc
    intro p hp hnot
    have hh : n.factorial.factorization p=0 := Finsupp.notMem_support_iff.mp hnot
    simp [hh]
  have tr (p : ℕ) (hp : p∈P) :
      (n.factorial.factorization p : ℝ)*Real.log p ≤
      n * ((101/100:ℝ)*(Real.log p/p) + if p<101 then 100 else 0) := by
    have pp := (mem_filter.mp hp).2
    have p2 := pp.two_le
    have p2r : (2:ℝ)≤p := by exact_mod_cast p2
    have mulN : (p-1)*n.factorial.factorization p ≤ n := by
      rw [Nat.sub_one_mul_factorization_factorial pp]
      exact Nat.sub_le _ _
    have mulR : ((p:ℝ)-1)*n.factorial.factorization p ≤ n := by
      have hc : ((p-1:ℕ):ℝ)*(n.factorial.factorization p:ℝ)≤(n:ℝ) := by exact_mod_cast mulN
      simpa only [Nat.cast_sub (show 1≤p by omega), Nat.cast_one] using hc
    have dl := Real.log_natCast_nonneg p
    by_cases small : p<101
    · rw [if_pos small]
      have pR : (p:ℝ)≤100 := by exact_mod_cast (show p≤100 by omega)
      have fact : (n.factorial.factorization p:ℝ) ≤ n := by
        nlinarith [mul_nonneg (sub_nonneg.mpr p2r) (Nat.cast_nonneg (α:=ℝ) (n.factorial.factorization p))]
      have lg : Real.log p≤100 := by linarith [Real.log_le_sub_one_of_pos (x:=(p:ℝ)) (by linarith)]
      have est := mul_le_mul fact lg dl hnR.le
      have poss : 0≤(101/100:ℝ)*(Real.log p/p) := by positivity
      nlinarith
    · rw [if_neg small, add_zero]
      have hr : (101:ℝ)≤p := by exact_mod_cast (show 101≤p by omega)
      have bnd : (n.factorial.factorization p:ℝ)*p ≤ (101/100:ℝ)*n := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α:=ℝ) (n.factorial.factorization p))]
      have out := mul_le_mul_of_nonneg_right bnd dl
      calc
        (n.factorial.factorization p:ℝ)*Real.log p = ((n.factorial.factorization p:ℝ)*p*Real.log p)/p := by field_simp
        _ ≤ ((101/100:ℝ)*n*Real.log p)/p := (div_le_div_iff_of_pos_right (by linarith)).2 out
        _ = n * ((101/100:ℝ)*(Real.log p/p)) := by ring
  have rest : ∑ p ∈ P, (if p<101 then (100:ℝ) else 0) ≤ 10100 := by
    rw [sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
    have hsub : P.filter (fun p => p<101) ⊆ range 101 := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    have cc := Finset.card_le_card hsub
    simp only [Finset.card_range] at cc
    have ccr : ((P.filter (fun p => p<101)).card:ℝ)≤101 := by exact_mod_cast cc
    linarith
  have u := sum_le_sum tr
  rw [←mul_sum,sum_add_distrib,←mul_sum,←hlog] at u
  change Real.log n.factorial ≤ n*((101/100:ℝ)*Sm n+_) at u
  have st := Stirling.le_log_factorial_stirling (n:=n) (by omega)
  have lo := Real.log_natCast_nonneg n
  have pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnR
  nlinarith [mul_nonneg hnR.le (sub_nonneg.mpr rest)]
/-- Monotonicity of Hm controls a difference of Lm across a band. -/
theorem log_window (a b : ℕ) (ha : 64 ≤ a) (hab : a ≤ b)
    (hn : 2000000 ≤ Real.log a) (hb : (b:ℝ) ≤ 12 * (a:ℝ)^2)
    (low : Real.log a - 10101 ≤ (101/100:ℝ) * Sm a) : Lm b - Lm a ≤ 3/4 := by
  have ar : (64:ℝ)≤a := by exact_mod_cast ha
  have br : (64:ℝ)≤b := by exact_mod_cast (ha.trans hab)
  have la : 0<Real.log a := by linarith
  have lb : 0<Real.log b := Real.log_pos (by linarith)
  have step : Hm b ≤ Hm a := by
    clear hb br lb
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (H_step k (ha.trans hk)).trans ih
  have cSmall : cM < 1 := by
    unfold cM
    linarith [Real.log_two_lt_d9]
  have bterm : 0≤ (Real.log b + cM - Sm b) / Real.log b :=
    div_nonneg (by linarith [mertens1 b (ha.trans hab)]) lb.le
  have aterm : (Real.log a + cM - Sm a) / Real.log a ≤ 1/50 := by
    rw [div_le_iff₀ la]
    linarith
  have inva : 1/(a:ℝ) ≤ 1/64 := by
    exact one_div_le_one_div_of_le (by norm_num) ar
  have invb : 0 ≤ 1/(b:ℝ) := by positivity
  have small12 : Real.log 12 ≤ 11 := by
    linarith [Real.log_le_sub_one_of_pos (x:=(12:ℝ)) (by norm_num)]
  have bb := Real.log_le_log (by linarith : (0:ℝ)<b) hb
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at bb
  change Real.log b ≤ Real.log 12 + 2 * Real.log a at bb
  have ratio : Real.log b / Real.log a ≤ (201/100:ℝ) := by
    rw [div_le_iff₀ la]
    linarith
  have boundLog :=
    Real.log_le_log (div_pos lb la) ratio
  rw [Real.log_div lb.ne' la.ne'] at boundLog
  have cap : Real.log (201/100:ℝ) ≤ 0.705 := by
    rw [show (201/100:ℝ)=2*(201/200) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (x:=(201/200:ℝ)) (by norm_num)]
  unfold Hm at step
  linarith

/-- Compare the reciprocal of a prime with its contribution to the logarithmic product. -/
theorem inv_sum_le_window (X : ℕ) (hX : 1 ≤ X) :
    (∑ p ∈ ((Icc 2 (3*X)).filter (fun p => Nat.Prime p ∧ X < p^2)), (1:ℝ)/p) ≤
    Lm (3*X) - Lm X.sqrt := by
  classical
  let S := (range (3*X+1)).filter Nat.Prime
  let T := (range (X.sqrt+1)).filter Nat.Prime
  have sub : T ⊆ S := by
    intro p hp
    obtain ⟨hp,pp⟩ := mem_filter.mp hp
    have := Nat.sqrt_le_self X
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hp; omega),pp⟩
  have eq : (Icc 2 (3*X)).filter (fun p => Nat.Prime p ∧ X < p^2) = S \ T := by
    ext p
    simp only [S,T,mem_filter,mem_Icc,mem_sdiff,mem_range,Nat.lt_succ_iff,←Nat.sqrt_lt']
    constructor
    · rintro ⟨⟨h2,h3⟩,pp,hx⟩
      exact ⟨⟨h3,pp⟩, fun h => (not_le.mpr hx) h.1⟩
    · rintro ⟨⟨h3, pp⟩,hout⟩
      exact ⟨⟨pp.two_le,h3⟩,pp,lt_of_not_ge (fun h => hout ⟨h,pp⟩)⟩
  rw [eq]
  have sum := Finset.sum_sdiff (f:=fun p : ℕ => -Real.log (1-1/(p:ℝ))) sub
  change _ + Lm X.sqrt = Lm (3*X) at sum
  rw [←sum,add_sub_cancel_right]
  apply sum_le_sum
  intro p hp
  have pp := (mem_filter.mp (mem_sdiff.mp hp).1).2
  have pr : (2:ℝ)≤p := by exact_mod_cast pp.two_le
  have v : 1/(p:ℝ)<1 := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith [Real.log_le_sub_one_of_pos (x:=1-1/(p:ℝ)) (by linarith)]

theorem eventually_band (hlow : ∀ n : ℕ, 2 ≤ n → Real.log n - 10101 ≤ (101/100:ℝ)*Sm n) :
    ∃ K : ℕ, ∀ X ≥ K, (∑ p ∈ (Icc 2 (3*X)).filter (fun p => Nat.Prime p ∧ X < p^2),
      (1:ℝ)/p) ≤ 3/4 := by
  obtain ⟨N,hn⟩ := exists_nat_gt (Real.exp 2000000)
  let M := max N 64
  refine ⟨M^2,?_⟩
  intro X hx
  have hN : M ≤ X.sqrt := Nat.le_sqrt'.mpr hx
  have h1 : 64 ≤ X.sqrt := (le_max_right N 64).trans hN
  have h2 : N ≤ X.sqrt := (le_max_left N 64).trans hN
  have e : Real.exp 2000000 < (X.sqrt:ℝ) := hn.trans_le (by exact_mod_cast h2)
  have lg : 2000000 ≤ Real.log X.sqrt :=
    le_of_lt ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) e)).mpr e)
  have xs := Nat.lt_succ_sqrt' X
  have sq := Nat.sqrt_le_self X
  have sN : 3*X ≤ 12 * X.sqrt^2 := by nlinarith
  exact (inv_sum_le_window X (by omega)).trans
    (log_window X.sqrt (3*X) h1 (by omega) lg (by exact_mod_cast sN) (hlow X.sqrt (by omega)))

theorem integer_band
    (hlow : ∀ n : ℕ, 2 ≤ n → Real.log n - 10101 ≤ (101/100:ℝ)*Sm n) :
    ∃ K : ℕ, ∀ X ≥ K,
      let P := (Icc 2 (3*X)).filter (fun p => Nat.Prime p ∧ X < p^2)
      ∀ w : ℕ, 4 * ∑ p ∈ P, w/p ≤ 3*w := by
  obtain ⟨K,hK⟩ := eventually_band hlow
  refine ⟨K,?_⟩
  intro X hX P w
  have bound : ∑ p ∈ P, (1:ℝ)/p ≤ 3/4 := hK X hX
  have compare : (∑ p ∈ P, ((w / p : ℕ):ℝ)) ≤ w * ∑ p ∈ P, (1:ℝ)/p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    simpa [div_eq_mul_inv] using (Nat.cast_div_le (α:=ℝ) (m:=w) (n:=p))
  have eff := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) w)
  have h : 4 * ∑ p ∈ P, ((w/p : ℕ):ℝ) ≤ 3*(w:ℝ) := by linarith
  exact_mod_cast h

end Erdos396PrimeReciprocalBand

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R2.H2 :=
  Erdos396PrimeReciprocalBand.integer_band Erdos396PrimeReciprocalBand.mertens_lower
