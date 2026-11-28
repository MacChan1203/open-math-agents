import OMAStatements.S_oeis_a357291
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.A357291Proof

open OMA.S_oeis_a357291

/-- Sum over the possible numbers of increments of size k in the available budget n. -/
def gapSum (k : ℕ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n / k + 1), f (n - k * i)

/-- The subset count in its gap parametrization, with a budget of n after the
mandatory first six positions. -/
def gapCount := gapSum 3 (gapSum 2 (gapSum 1 (fun m => (2 : ℤ) ^ m)))

def subsetCount (n : ℕ) : ℤ := if n < 6 then 0 else gapCount (n - 6)


theorem frame_unique {s : Finset ℕ} {u v z a b c : ℕ}
    (h₁ : Frame s u v z) (h₂ : Frame s a b c) : u = a ∧ v = b ∧ z = c := by
  obtain ⟨hu, huv, hvz, us, vs, zs, H⟩ := h₁
  obtain ⟨ha, hab, hbc, as, bs, cs, K⟩ := h₂
  have h := H a as
  have k := K u us
  have eu : u = a := by omega
  subst a
  have h := H b bs
  have k := K v vs
  have ev : v = b := by omega
  subst b
  have h := H c cs
  have k := K z zs
  exact ⟨rfl, rfl, by omega⟩

/-- The three endpoint offsets and the choice of additional elements. -/
def Words (m : ℕ) :=
  (i : Fin (m/3 + 1)) × (j : Fin ((m-3*i.val)/2 + 1)) ×
  (k : Fin (m-3*i.val-2*j.val+1)) × Finset (Fin (m-3*i.val-2*j.val-k.val))

def pack (u v z : ℕ) {m : ℕ} (t : Finset (Fin m)) : Finset ℕ :=
  insert u (insert v (insert z (t.image (fun x => v+1+x.val))))

theorem mem_pack (u v z w : ℕ) {m : ℕ} (t : Finset (Fin m)) :
    w ∈ pack u v z t ↔ w = u ∨ w = v ∨ w = z ∨ ∃ x ∈ t, v+1+x.val = w := by
  simp [pack]

theorem pack_frame (u v z : ℕ) {m : ℕ} (t : Finset (Fin m))
    (hu : 0 < u) (hv : u < v) (hz : u + 2*v + 1 + m = z) : Frame (pack u v z t) u v z := by
  refine ⟨hu, hv, by omega, ?_, ?_, ?_, ?_⟩
  · simp [pack]
  · simp [pack]
  · simp [pack]
  intro w hw
  rcases (mem_pack _ _ _ _ _).mp hw with h|h|h|⟨x,hx,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have := x.isLt
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))

def encode (m : ℕ) : Words m → {s : Finset ℕ // Good (m+6) s}
  | ⟨i,j,k,t⟩ => ⟨pack (1+i.val) (2+i.val+j.val) (m+6-k.val) t, by
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      refine ⟨_, _, _, Nat.sub_le _ _, pack_frame _ _ _ t (by omega) (by omega) ?_⟩
      omega⟩

theorem optional_recovered (u v z : ℕ) {l : ℕ} (t : Finset (Fin l)) (x : Fin l)
    (hu : u < v) (hz : u+2*v+1+l=z) :
    v+1+x.val ∈ pack u v z t ↔ x ∈ t := by
  rw [mem_pack]
  have hx := x.isLt
  constructor
  · rintro (h|h|h|⟨y,hy,h⟩)
    · omega
    · omega
    · omega
    · have : y = x := Fin.ext (by omega)
      simpa [this] using hy
  · exact fun h => Or.inr (Or.inr (Or.inr ⟨x,h,rfl⟩))

theorem encode_inj (m : ℕ) : Function.Injective (encode m) := by
  rintro ⟨i,j,k,t⟩ ⟨i',j',k',t'⟩ eq
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hi' := i'.isLt
  have hj' := j'.isLt
  have hk' := k'.isLt
  have h1 := pack_frame (1+i.val) (2+i.val+j.val) (m+6-k.val) t (by omega) (by omega) (by omega)
  have h2 := pack_frame (1+i'.val) (2+i'.val+j'.val) (m+6-k'.val) t' (by omega) (by omega) (by omega)
  have he := congrArg Subtype.val eq
  change pack _ _ _ t = pack _ _ _ t' at he
  rw [←he] at h2
  obtain ⟨ei,ej,ek⟩ := frame_unique h1 h2
  have e1 : i = i' := Fin.ext (by omega)
  subst i'
  have e2 : j = j' := Fin.ext (by omega)
  subst j'
  have e3 : k = k' := Fin.ext (by omega)
  subst k'
  suffices t = t' by cases this; rfl
  ext x
  rw [← optional_recovered (1+i.val) (2+i.val+j.val) (m+6-k.val) t x (by omega) (by omega),
      he, optional_recovered _ _ _ t' x (by omega) (by omega)]

theorem encode_surj (m : ℕ) : Function.Surjective (encode m) := by
  rintro ⟨s,⟨u,v,z,hzn,hu,hv,hz,us,vs,zs,H⟩⟩
  let i : Fin (m/3+1) := ⟨u-1,by omega⟩
  let j : Fin ((m-3*i.val)/2+1) := ⟨v-u-1,by dsimp [i]; omega⟩
  let k : Fin (m-3*i.val-2*j.val+1) := ⟨m+6-z,by dsimp [i,j]; omega⟩
  let l := m-3*i.val-2*j.val-k.val
  let t : Finset (Fin l) := Finset.univ.filter fun x => v+1+x.val ∈ s
  have ei : 1+i.val = u := by dsimp [i]; omega
  have ej : 2+i.val+j.val = v := by dsimp [i,j]; omega
  have ek : m+6-k.val = z := by dsimp [k]; omega
  have el : u+2*v+1+l=z := by dsimp [l,i,j,k]; omega
  refine ⟨⟨i,j,k,t⟩, Subtype.ext ?_⟩
  change pack _ _ _ t = s
  rw [ei,ej,ek]
  ext w
  rw [mem_pack]
  constructor
  · rintro (rfl|rfl|rfl|⟨x,hx,rfl⟩)
    · exact us
    · exact vs
    · exact zs
    · simpa [t] using hx
  · intro hw
    rcases H w hw with h|h|h|⟨hv',hz'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · let x : Fin l := ⟨w-v-1, by omega⟩
      have ex : v+1+x.val=w := by dsimp [x]; omega
      exact Or.inr (Or.inr (Or.inr ⟨x,by simpa [t,ex] using hw,ex⟩))

theorem literal_eq_gap (m : ℕ) : (literalCount (m+6) : ℤ) = gapCount m := by
  classical
  let e := Equiv.ofBijective (encode m) ⟨encode_inj m,encode_surj m⟩
  unfold literalCount
  rw [← Nat.card_congr e]
  unfold Words
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sigma, Fintype.card_finset, Fintype.card_fin, Nat.cast_sum,
    Nat.cast_pow, Nat.cast_ofNat]
  unfold gapCount gapSum
  simp only [Nat.div_one, Nat.one_mul]
  simp_rw [← Fin.sum_univ_eq_sum_range]

theorem literalCount_eq (n : ℕ) : (literalCount n : ℤ) = subsetCount n := by
  by_cases hn : n < 6
  · have : IsEmpty {s : Finset ℕ // Good n s} := ⟨by
      rintro ⟨s,⟨u,v,z,hzn,hu,hv,hz,_⟩⟩
      omega⟩
    simp [literalCount, subsetCount, hn, Nat.card_of_isEmpty]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6,by omega⟩
    simpa [subsetCount] using literal_eq_gap m


theorem gapSum_step (k : ℕ) (hk : 0 < k) (f : ℕ → ℤ) (n : ℕ) :
    gapSum k f (n+k) = f (n+k) + gapSum k f n := by
  unfold gapSum
  rw [Nat.add_div_right _ hk, Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_add, Nat.mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  omega

theorem gapCount_recurrence (n : ℕ) :
    gapCount (n+7) =
      3 * gapCount (n+6) - gapCount (n+5) - 2 * gapCount (n+4) - gapCount (n+3) +
      gapCount (n+2) + 3 * gapCount (n+1) - 2 * gapCount n := by
  let p := fun m : ℕ => (2 : ℤ) ^ m
  let u := gapSum 1 p
  let v := gapSum 2 u
  let g := gapSum 3 v
  have h3 (m : ℕ) : g (m + 3) = v (m + 3) + g m := gapSum_step 3 (by decide) _ _
  have h2 (m : ℕ) : v (m + 2) = u (m + 2) + v m := gapSum_step 2 (by decide) _ _
  have h1 (m : ℕ) : u (m + 1) = p (m + 1) + u m := gapSum_step 1 (by decide) _ _
  have h0 (m : ℕ) : p (m + 1) = 2 * p m := by simp [p, pow_succ, mul_comm]
  change g (n+7) = 3*g (n+6) - g (n+5) - 2*g (n+4) - g (n+3) +
    g (n+2) + 3*g (n+1) - 2*g n
  have h30 := h3 n
  have h31 := h3 (n+1)
  have h32 := h3 (n+2)
  have h33 := h3 (n+3)
  have h34 := h3 (n+4)
  have h23 := h2 (n+3)
  have h24 := h2 (n+4)
  have h25 := h2 (n+5)
  have h15 := h1 (n+5)
  have h16 := h1 (n+6)
  have h06 := h0 (n+6)
  simp only [Nat.add_assoc] at *
  linarith only [h30,h31,h32,h33,h34,h23,h24,h25,h15,h16,h06]

theorem count_recurrence (n : ℕ) :
    subsetCount (n+7) =
      3 * subsetCount (n+6) - subsetCount (n+5) - 2 * subsetCount (n+4) - subsetCount (n+3) +
      subsetCount (n+2) + 3 * subsetCount (n+1) - 2 * subsetCount n := by
  by_cases hn : n < 6
  · interval_cases n <;> decide
  · obtain ⟨m,rfl⟩ : ∃ m, n = 6 + m := ⟨n-6, by omega⟩
    have shifted (k : ℕ) : subsetCount ((6+m)+k) = gapCount (m+k) := by
      unfold subsetCount
      rw [if_neg (by omega)]
      congr 1
      omega
    have atZero : subsetCount (6+m) = gapCount m := by simpa using shifted 0
    simp only [shifted, atZero]
    exact gapCount_recurrence m

/-- Periodic correction after multiplying the conjectured approximation by 84. -/
def correction (n : ℕ) : ℤ :=
  match n % 6 with
  | 0 => 4
  | 1 => 15
  | 2 => 16
  | 3 => 11
  | 4 => 8
  | _ => 23

lemma correction_rec (n : ℕ) :
    correction (n+7) = 3*correction (n+6) - correction (n+5)
      - 2*correction (n+4) - correction (n+3) + correction (n+2)
      + 3*correction (n+1) - 2*correction n := by
  have h : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 6 <;> norm_num [correction, Nat.add_mod, hr]

lemma correction_bounds (n : ℕ) : 0 < correction n ∧ correction n < 42 := by
  unfold correction
  split <;> decide

def model (n : ℕ) : ℤ := 4 * 2^n - 7 * (n : ℤ)^2 + 14 * n - correction n

lemma model_rec (n : ℕ) :
    model (n+7) = 3*model (n+6) - model (n+5) - 2*model (n+4) - model (n+3)
      + model (n+2) + 3*model (n+1) - 2*model n := by
  simp only [model, pow_add, Nat.cast_add, Nat.cast_ofNat, correction_rec n]
  ring

lemma exact_count (n : ℕ) : 84 * subsetCount n = model n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
    | m+7 =>
      rw [count_recurrence, model_rec]
      linear_combination 3 * ih (m+6) (by omega) - ih (m+5) (by omega)
        - 2 * ih (m+4) (by omega) - ih (m+3) (by omega) + ih (m+2) (by omega)
        + 3 * ih (m+1) (by omega) - 2 * ih m (by omega)

end OMA.A357291Proof

open OMA.A357291Proof OMA.S_oeis_a357291

theorem OMA.solution : type_of% @OMA.S_oeis_a357291.main := by
  intro n
  rw [literalCount_eq]
  have h := exact_count n
  unfold model at h
  have he : 84 * (subsetCount n : ℚ) = 4 * (2 : ℚ)^n - 7 * (n : ℚ)^2 + 14 * n - correction n := by
    exact_mod_cast h
  have hb := correction_bounds n
  obtain ⟨hp, hl⟩ := hb
  have hp' : 0 < (correction n : ℚ) := by exact_mod_cast hp
  have hl' : (correction n : ℚ) < 42 := by exact_mod_cast hl
  symm
  apply round_eq_iff.mpr
  constructor <;> linarith
