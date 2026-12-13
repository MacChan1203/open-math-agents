import OMAReductions.R_mo_332846_R1

-- The reduction also verifies this fact privately using a measure.
-- Here we build the accessibility proof directly by induction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-332846.R1.lean (bigdegenenergy)
theorem OMA.solution : OMA.R_mo_332846_R1.H1 := by
  unfold OMA.R_mo_332846_R1.H1
  constructor
  intro n
  induction n with
  | zero =>
    constructor
    intro m hm
    exact (Nat.succ_ne_zero m hm).elim
  | succ n ih =>
    constructor
    intro m hm
    have h : m = n := Nat.succ.inj hm
    subst m
    exact ih
