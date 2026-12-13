import OMAReductions.R_mo_490792_R1_H2_R1

/-!
Binary modular powering with an accumulator. The zero-fuel branch retains
the exact expression, so correctness needs no fuel bound. Each of the
closed evaluations below is checked by kernel reduction.
-/

namespace LeylandSeven

private def check (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, r => (r * a ^ e) % m
  | s + 1, a, e, r =>
    if e = 0 then r % m else
    check m s (a * a % m) (e / 2) (if e % 2 = 0 then r else r * a % m)

private lemma check_spec (m s a e r : ℕ) : check m s a e r = (r * a ^ e) % m := by
  induction s generalizing a e r with
  | zero => rfl
  | succ s ih =>
    rw [check]
    split
    · subst e; simp
    · rw [ih]
      by_cases he : e % 2 = 0
      · rw [if_pos he, Nat.mul_mod, ← Nat.pow_mod, ← sq, ← pow_mul,
          show 2 * (e / 2) = e by omega, ← Nat.mul_mod]
      · rw [if_neg he, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul,
          ← Nat.mul_mod, Nat.mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private def fails (n : ℕ) : Prop :=
  let m := n ^ 6 + 6 ^ n
  (check m (3 * n) 7 (m / 2) 1 + 1) % m ≠ 0

private lemma exclude (n : ℕ) (h : fails n) :
    ¬ (n ^ 6 + 6 ^ n ∣ 7 ^ ((n ^ 6 + 6 ^ n) / 2) + 1) := by
  intro hd
  apply h
  rw [check_spec, one_mul, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd hd

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test35 : fails 35 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test77 : fails 77 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test119 : fails 119 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test161 : fails 161 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test203 : fails 203 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test245 : fails 245 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test287 : fails 287 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test329 : fails 329 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test371 : fails 371 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test413 : fails 413 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test455 : fails 455 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test497 : fails 497 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test539 : fails 539 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test581 : fails 581 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test623 : fails 623 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test665 : fails 665 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test707 : fails 707 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test749 : fails 749 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test791 : fails 791 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test833 : fails 833 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test875 : fails 875 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test917 : fails 917 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test959 : fails 959 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1001 : fails 1001 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1043 : fails 1043 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1085 : fails 1085 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1127 : fails 1127 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1169 : fails 1169 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1211 : fails 1211 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1253 : fails 1253 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1295 : fails 1295 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1337 : fails 1337 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1379 : fails 1379 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1421 : fails 1421 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1463 : fails 1463 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1505 : fails 1505 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1547 : fails 1547 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1589 : fails 1589 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1631 : fails 1631 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1673 : fails 1673 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1715 : fails 1715 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1757 : fails 1757 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1799 : fails 1799 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1841 : fails 1841 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1883 : fails 1883 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1925 : fails 1925 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test1967 : fails 1967 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2009 : fails 2009 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2051 : fails 2051 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2093 : fails 2093 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2135 : fails 2135 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2177 : fails 2177 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2219 : fails 2219 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2261 : fails 2261 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2303 : fails 2303 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2345 : fails 2345 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2387 : fails 2387 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2429 : fails 2429 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2471 : fails 2471 := by unfold fails; decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 5000000 in
private theorem test2513 : fails 2513 := by unfold fails; decide +kernel

end LeylandSeven

open LeylandSeven

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_mo_490792_R1_H2_R1.H2 := by
  intro n hn h
  apply exclude
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, k < 60 ∧ n = 42 * k + 35 := ⟨n / 42, by omega, by omega⟩
  interval_cases k
  · exact test35
  · exact test77
  · exact test119
  · exact test161
  · exact test203
  · exact test245
  · exact test287
  · exact test329
  · exact test371
  · exact test413
  · exact test455
  · exact test497
  · exact test539
  · exact test581
  · exact test623
  · exact test665
  · exact test707
  · exact test749
  · exact test791
  · exact test833
  · exact test875
  · exact test917
  · exact test959
  · exact test1001
  · exact test1043
  · exact test1085
  · exact test1127
  · exact test1169
  · exact test1211
  · exact test1253
  · exact test1295
  · exact test1337
  · exact test1379
  · exact test1421
  · exact test1463
  · exact test1505
  · exact test1547
  · exact test1589
  · exact test1631
  · exact test1673
  · exact test1715
  · exact test1757
  · exact test1799
  · exact test1841
  · exact test1883
  · exact test1925
  · exact test1967
  · exact test2009
  · exact test2051
  · exact test2093
  · exact test2135
  · exact test2177
  · exact test2219
  · exact test2261
  · exact test2303
  · exact test2345
  · exact test2387
  · exact test2429
  · exact test2471
  · exact test2513
