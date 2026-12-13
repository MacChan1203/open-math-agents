import OMAStatements.S_oeis_a326823

-- A326823. Descent and coalescence with a smaller start.
-- Credit: @MacChan1203
-- The odd upper square descent is inspired by @PianothShaveck, note 955827.
-- The other test traces a displacement through any finite mix of steps.
-- It does not require the orbit itself to fall below its starting value.

namespace OMA.R_oeis_a326823_R1
open OMA.S_oeis_a326823

-- Below an odd upper square, paired additions and halvings shrink the gap.
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n.sqrt % 2 = 0 →
    ∃ i : ℕ, 0 < f^[i] n ∧ f^[i] n < n

-- The shifted trajectory follows the original for k steps, then catches up
-- in two more steps by reaching twice the unshifted state and halving.
def H2 : Prop := ∀ (n k : ℕ) (d : ℕ → ℕ),
    (0 < d 0 ∧ d 0 < n ∧
    (∀ j : ℕ, j < k →
      if f^[j] n % 2 = 0 then d j = 2 * d (j + 1)
      else d j % 2 = 0 ∧ d j = d (j + 1) ∧
        (f^[j] n).sqrt ^ 2 + d j ≤ f^[j] n) ∧
    (f^[k] n).sqrt ^ 2 + d k ≤ f^[k] n ∧
    (f^[k] n - d k) % 2 = 1 ∧
    f^[k] n + d k = ((f^[k] n).sqrt + 1) ^ 2) →
    f^[k + 2] (n - d 0) = f^[k] n

-- The remaining task is to find either a descent or an admissible shift
-- for odd starts in even upper square bands with no smaller predecessor.
def H3 : Prop := ∀ n : ℕ, 1 < n → n ≠ 9 → n ≠ 11 → n % 2 = 1 → n.sqrt % 2 = 1 →
    (∀ m : ℕ, 0 < m → m < n → f m ≠ n) →
    (∃ i : ℕ, 0 < f^[i] n ∧ f^[i] n < n) ∨
      ∃ (k : ℕ) (d : ℕ → ℕ),
        0 < d 0 ∧ d 0 < n ∧
        (∀ j : ℕ, j < k →
          if f^[j] n % 2 = 0 then d j = 2 * d (j + 1)
          else d j % 2 = 0 ∧ d j = d (j + 1) ∧
            (f^[j] n).sqrt ^ 2 + d j ≤ f^[j] n) ∧
        (f^[k] n).sqrt ^ 2 + d k ≤ f^[k] n ∧
        (f^[k] n - d k) % 2 = 1 ∧
        f^[k] n + d k = ((f^[k] n).sqrt + 1) ^ 2

-- Both distinguished values return to themselves, so a hit survives
-- discarding any finite prefix, even when it occurred before the meeting.
theorem forward (x : ℕ) (hx : ∃ i : ℕ, f^[i] x = 1 ∨ f^[i] x = 11) :
    ∃ i : ℕ, f^[i] (f x) = 1 ∨ f^[i] (f x) = 11 := by
  obtain ⟨i, hi⟩ := hx
  cases i with
  | zero =>
    change x = 1 ∨ x = 11 at hi
    cases hi with
    | inl h => subst x; exact ⟨7, Or.inl (by decide +kernel)⟩
    | inr h => subst x; exact ⟨16, Or.inr (by decide +kernel)⟩
  | succ i => exact ⟨i, hi⟩

theorem along (x k : ℕ) :
    (∃ i : ℕ, f^[i] x = 1 ∨ f^[i] x = 11) ↔
    (∃ i : ℕ, f^[i] (f^[k] x) = 1 ∨ f^[i] (f^[k] x) = 11) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih (f x)]
    constructor
    · exact forward x
    · intro h
      obtain ⟨i, hi⟩ := h
      exact ⟨i + 1, hi⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a326823.main := by
  intro h1 h2 h3 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have drop : (∃ i : ℕ, 0 < f^[i] n ∧ f^[i] n < n) →
        ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 11 := by
      intro h
      obtain ⟨i, hp, hl⟩ := h
      exact (along n i).mpr (ih _ hl hp)
    by_cases h : n = 1 ∨ n = 11
    · exact ⟨0, h⟩
    -- The start 9 reaches the 11-cycle without ever dropping below 9.
    -- Its first step is at a square, so no positive downward shift works.
    by_cases h9 : n = 9
    · subst n
      exact ⟨17, Or.inr (by decide +kernel)⟩
    by_cases he : n % 2 = 0
    · apply drop
      refine ⟨1, ?_⟩
      change 0 < f n ∧ f n < n
      rw [f, if_pos he]
      omega
    by_cases hs : n.sqrt % 2 = 0
    · by_cases h5 : 5 ≤ n
      · exact drop (h1 n h5 hs)
      · have h3n : n = 3 := by omega
        subst n
        exact ⟨6, Or.inl (by decide +kernel)⟩
    by_cases hp : ∃ m : ℕ, 0 < m ∧ m < n ∧ f m = n
    · obtain ⟨m, hm, hl, heq⟩ := hp
      rw [← heq]
      exact forward m (ih m hl hm)
    have noPred : ∀ m : ℕ, 0 < m → m < n → f m ≠ n :=
      fun m hm hl heq => hp ⟨m, hm, hl, heq⟩
    cases h3 n (by omega) h9 (by omega) (by omega) (by omega) noPred with
    | inl hd => exact drop hd
    | inr hc =>
      obtain ⟨k, d, hd⟩ := hc
      have hpos := hd.1
      have hlt := hd.2.1
      apply (along n k).mpr
      rw [← h2 n k d hd]
      exact (along (n - d 0) (k + 2)).mp (ih _ (by omega) (by omega))

end OMA.R_oeis_a326823_R1
