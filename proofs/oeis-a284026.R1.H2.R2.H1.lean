import OMAReductions.R_oeis_a284026_R1_H2_R2

-- Step oeis-a284026.R1.H2.R2.H1
-- Credit: @MacChan1203
-- Source: https://oeis.org/A284026

namespace OMA.A284026Startup

open OMA.S_oeis_a284026 OMA.R_oeis_a284026_R1.Rule782

/-- Run Rule 782 on an arbitrary initial configuration. -/
def step (f : ℤ → ℤ → Bool) (i j : ℤ) : Bool :=
  (782 : ℕ).testBit ((f i j).toNat + 2 * ((f (i + 1) j).toNat +
      (f (i - 1) j).toNat + (f i (j + 1)).toNat + (f i (j - 1)).toNat))

def roll (f : ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → Bool
  | 0 => f
  | d + 1 => step (roll f d)

/-- Restart the dynamics at the last generation in the certified table. -/
lemma atOffset (d : ℕ) : cell 782 (22 + d) = roll (cell 782 22) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change step (cell 782 (22 + d)) = step (roll (cell 782 22) d)
    rw [ih]

end OMA.A284026Startup

open OMA.A284026Startup OMA.R_oeis_a284026_R1.Rule782

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a284026_R1_H2_R2.H1 := by
  have seed := funext fun (i : ℤ) => funext fun (j : ℤ) => cell_eq_gridVal 22 le_rfl i j
  unfold OMA.R_oeis_a284026_R1_H2_R2.H1
  rw [show (23 : ℕ) = 22 + 1 by rfl, show (25 : ℕ) = 22 + 3 by rfl,
      show (27 : ℕ) = 22 + 5 by rfl, show (28 : ℕ) = 22 + 6 by rfl]
  simp only [atOffset, seed]
  decide +kernel
