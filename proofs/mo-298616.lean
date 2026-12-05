import OMAStatements.S_mo_298616

/-- Differentiate the integrating-factor formula and simplify the resulting ODE. -/
theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hs hm hg hn β a c d p q M v f
  have integralDeriv {w : ℝ → ℝ} (hw : Continuous w) x :=
    (hw.integral_hasStrictDerivAt a x).hasDerivAt
  have nonzero x := pow_ne_zero 2 (hn x)
  have hp : Continuous p := (continuous_const.mul hm).div (hs.pow 2) nonzero
  have hq : Continuous q := (continuous_const.mul (continuous_const.sub hg)).div (hs.pow 2) nonzero
  have hM (x : ℝ) : HasDerivAt M (M x * p x) x := (integralDeriv hp x).exp
  have hMc := continuous_iff_continuousAt.2 fun x => (hM x).continuousAt
  have hv x := ((integralDeriv (hMc.mul hq) x).const_add d).div (hM x) (Real.exp_ne_zero _)
  have hvc := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hf : deriv f = v := funext fun x => ((integralDeriv hvc x).const_add c).deriv
  refine ⟨by simp [f], by simp [hf, v, M], fun x => ?_⟩
  rw [hf, show deriv v x = _ from (hv x).deriv]
  dsimp [p, q, M, v]
  field_simp [hn x, Real.exp_ne_zero] <;> ring
