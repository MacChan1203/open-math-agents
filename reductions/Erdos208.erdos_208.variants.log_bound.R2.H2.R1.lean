import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2
import Mathlib

-- Credit: @MacChan1203
namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1

open Erdos208.erdos208

/-- Sieve step. In a vacant block, discard positions covered by squares
of bases from 2 through L. The small-square estimate in the root R1.H1
leaves at least L distinct positions. Each needs a large prime square. -/
def H1 : Prop :=
  ∀ n L : ℕ, 8 ≤ L → s n + 8 * L < s (n + 1) →
    ∃ y : Fin L → ℕ, Function.Injective y ∧
      ∀ i, y i ∈ Finset.Ioc (s n) (s n + 8 * L) ∧
        ∃ p : ℕ, p.Prime ∧ L < p ∧ p * p ∣ y i

/-- Arithmetic step. A simultaneous system of distinct prime-square
congruences at L distinct positions in a block forces a large origin.
There is no squarefree or consecutive-gap assumption here. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ x L : ℕ, 2 ≤ x → 8 ≤ L →
    ∀ y p : Fin L → ℕ, Function.Injective y → Function.Injective p →
      (∀ i, y i ∈ Finset.Ioc x (x + 8 * L) ∧
        (p i).Prime ∧ L < p i ∧ p i * p i ∣ y i) →
      L ≤ C * Nat.log 2 x

lemma unique_hit {x L p a b : ℕ} (hL : 8 ≤ L) (hp : L < p)
    (ha : a ∈ Finset.Ioc x (x + 8 * L)) (hb : b ∈ Finset.Ioc x (x + 8 * L))
    (da : p * p ∣ a) (db : p * p ∣ b) : a = b := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Ioc.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_Ioc.mp hb
  have big : 8 * L < p * p := by
    calc
      8 * L ≤ L * L := Nat.mul_le_mul_right L hL
      _ < p * p := by nlinarith [Nat.mul_le_mul (Nat.succ_le_of_lt hp) (Nat.succ_le_of_lt hp)]
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub db da)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub da db)
    omega

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H2 := by
  rintro sieve ⟨C, bound⟩
  refine ⟨8 * (C + 8), 2, ?_⟩
  intro n hn
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos208.erdos_208.variants.log_bound.R2.H1.lean (strict monotonicity)
  have mono : StrictMono s := Nat.nth_strictMono
    (Nat.infinite_setOf_prime.mono fun p (hp : p.Prime) => hp.prime.squarefree)
  have hx : 2 ≤ s n := hn.trans (mono.id_le n)
  have hd : 1 ≤ Nat.log 2 (s n) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hx)
  let L := (C + 8) * Nat.log 2 (s n)
  have hL : 8 ≤ L := by unfold L; nlinarith
  rw [Nat.mul_assoc]
  change s (n + 1) ≤ s n + 8 * L
  by_contra! gap
  obtain ⟨y, inj, hits⟩ := sieve n L hL gap
  choose p h using fun i => (hits i).2
  have pinj : Function.Injective p := by
    intro i j eq
    apply inj
    apply unique_hit hL (h i).2.1 (hits i).1 (hits j).1 (h i).2.2
    rw [eq]
    exact (h j).2.2
  have small := bound (s n) L hx hL y p inj pinj (fun i => ⟨(hits i).1, h i⟩)
  unfold L at small
  nlinarith

end OMA.R_Erdos208_erdos_208_variants_log_bound_R2_H2_R1
