import OMAStatements.S_mo_412623

-- Credit: @MacChan1203
/-!
# Compress the orbit to successive minima of infinite tails

A strict tail minimum must start with two multiplications. The first
multiplication crosses a decimal boundary. Keep just these candidate
vertices, linking x to y when a finite forward walk from x first hits y
from above after leaving x. Only the endpoints need the digit tests.
-/

namespace OMA.R_mo_412623_R2

open OMA.S_mo_412623

/-- Arithmetic test at the start of a strictly higher tail. -/
def H1 : Prop :=
  ∀ x : ℕ, x < step x → x < step (step x) →
    let d := (Nat.digits 10 x).length
    let e := (Nat.digits 10 (x * d)).length
    ¬ d ∣ x ∧ d < e ∧ ¬ e ∣ x * d

/-- Select the minimum of the whole sequence, then the minimum of the
tail strictly after each selected index. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, Function.Injective f →
    ∃ a : ℕ → ℕ, (∀ i, a i < a (i + 1)) ∧
      (∀ i t, a i < t → f (a i) < f t) ∧
      ∀ i t, a i < t → f (a (i + 1)) ≤ f t

/-- The remaining obstruction is an infinite ascending chain in the
compressed graph. An edge ends at a new low among the positive times
of its finite walk. In particular its endpoint is at most x times d. -/
def H3 : Prop :=
  ¬ ∃ v : ℕ → ℕ,
    (∀ i, v i < v (i + 1)) ∧
    (∀ i, let d := (Nat.digits 10 (v i)).length
          let e := (Nat.digits 10 (v i * d)).length
          ¬ d ∣ v i ∧ d < e ∧ ¬ e ∣ v i * d) ∧
    ∀ i, ∃ k : ℕ, 0 < k ∧ step^[k] (v i) = v (i + 1) ∧
      ∀ j : ℕ, 0 < j → j < k → v (i + 1) < step^[j] (v i)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_412623.main := by
  intro test select exclude n _
  let f : ℕ → ℕ := fun i => step^[i] n
  have shift (i j : ℕ) : step^[j] (f i) = f (i + j) := by
    dsimp only [f]
    rw [← Function.iterate_add_apply, Nat.add_comm j i]
  by_cases rep : ∃ i j, i < j ∧ f i = f j
  · obtain ⟨i, j, hij, eq⟩ := rep
    refine ⟨i, j - i, by omega, ?_⟩
    intro t ht
    change f (t + (j - i)) = f t
    calc
      _ = f (j + (t - i)) := by rw [show t + (j - i) = j + (t - i) by omega]
      _ = f (i + (t - i)) := by rw [← shift, ← shift i, eq]
      _ = f t := by rw [show i + (t - i) = t by omega]
  have inj : Function.Injective f := by
    intro i j eq
    by_cases h : i < j
    · exact (rep ⟨i, j, h, eq⟩).elim
    by_cases g : j < i
    · exact (rep ⟨j, i, g, eq.symm⟩).elim
    omega
  obtain ⟨a, inc, low, nextLow⟩ := select f inj
  exfalso
  apply exclude
  refine ⟨fun i => f (a i), fun i => low i _ (inc i), ?_, ?_⟩
  · intro i
    apply test (f (a i))
    · change f (a i) < step^[1] (f (a i))
      rw [shift]
      exact low i _ (by omega)
    · change f (a i) < step^[2] (f (a i))
      rw [shift]
      exact low i _ (by omega)
  · intro i
    have hi := inc i
    refine ⟨a (i + 1) - a i, by omega, ?_, ?_⟩
    · rw [shift, show a i + (a (i + 1) - a i) = a (i + 1) by omega]
    · intro j hj hjk
      rw [shift]
      exact Nat.lt_of_le_of_ne (nextLow i _ (by omega)) (fun h => by
        have := inj h
        omega)

end OMA.R_mo_412623_R2
