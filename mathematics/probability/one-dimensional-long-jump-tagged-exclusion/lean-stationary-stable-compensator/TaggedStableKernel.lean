import TaggedStableCells
open Set MeasureTheory Filter Finset
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo

noncomputable def wavePhase (θ x : ℝ) : ℂ := ((θ*x:ℝ):ℂ)*Complex.I
noncomputable def wave (θ x : ℝ) : ℂ := Complex.exp (wavePhase θ x)-1-wavePhase θ x
noncomputable def stableDensity (α θ x : ℝ) : ℂ := wave θ x / ((x^(1+α):ℝ):ℂ)
noncomputable def powerJump (α θ A : ℝ) (n : ℕ) : ℂ :=
  wave θ (((n:ℝ)+1)/A) / ((((n:ℝ)+1)^(1+α):ℝ):ℂ)

theorem wave_phase_norm (θ x : ℝ) (hx : 0≤x) : ‖wavePhase θ x‖=|θ| *x := by
  simp [wavePhase,norm_mul,abs_mul,abs_of_nonneg hx]

theorem wave_norm_small (θ x : ℝ) (hx : 0≤x) (h1 : x≤1) :
    ‖wave θ x‖≤ θ^2*Real.exp |θ| *x^2 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (wavePhase θ x) 2
  simp [Finset.sum_range_succ,Nat.factorial] at h
  have hnorm : ‖wavePhase θ x‖≤|θ| := by
    rw [wave_phase_norm θ x hx]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  refine (show ‖wave θ x‖≤‖wavePhase θ x‖^2*Real.exp ‖wavePhase θ x‖ from by
    simpa [wave,sub_sub] using h).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnorm) (sq_nonneg _)).trans_eq ?_
  rw [wave_phase_norm θ x hx,mul_pow,sq_abs]
  ring

theorem wave_norm_large (θ x : ℝ) (h1 : 1≤x) : ‖wave θ x‖≤(2+|θ|)*x := by
  have hx : 0≤x := by linarith
  have hn : ‖Complex.exp (wavePhase θ x)‖=1 := by simp [Complex.norm_exp,wavePhase,Complex.mul_re]
  have h := (norm_sub_le (Complex.exp (wavePhase θ x)-1) (wavePhase θ x)).trans
    (add_le_add_right (norm_sub_le (Complex.exp (wavePhase θ x)) 1) _)
  rw [hn,norm_one,wave_phase_norm _ _ hx] at h
  dsimp [wave]
  refine h.trans ?_
  nlinarith only [h1]

theorem wave_norm_between (θ x q : ℝ) (hx : 0<x) (hq1 : 1≤q) (hq2 : q≤2) :
    ‖wave θ x‖≤varianceEnvelope θ*x^q := by
  have hac : θ^2*Real.exp |θ|≤varianceEnvelope θ := by unfold varianceEnvelope; linarith [abs_nonneg θ]
  have hbc : 2+|θ|≤varianceEnvelope θ := by
    unfold varianceEnvelope
    have : 0≤θ^2*Real.exp |θ| := by positivity
    linarith
  by_cases h1 : x≤1
  · have hv : x^2 ≤ x^q := by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hx h1 hq2
    have hc : 0≤varianceEnvelope θ := (show 0≤θ^2*Real.exp |θ| by positivity).trans hac
    exact (wave_norm_small θ x hx.le h1).trans (mul_le_mul hac hv (sq_nonneg _) hc)
  · have hv := le_of_not_ge h1
    refine (wave_norm_large θ x hv).trans
      (mul_le_mul hbc ?_ hx.le (hbc.trans' (by positivity)))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (x:=x) hv hq1

theorem stable_density_norm {α θ x q : ℝ} (hx : 0<x) (hq1 : 1≤q) (hq2 : q≤2) :
    ‖stableDensity α θ x‖≤varianceEnvelope θ*x^(q-1-α) := by
  unfold stableDensity
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx _)]
  exact (div_le_div_of_nonneg_right (wave_norm_between θ x q hx hq1 hq2)
    (Real.rpow_nonneg hx.le _)).trans_eq (by
      rw [mul_div_assoc,←Real.rpow_sub hx]; congr 1; ring)

theorem measurable_stableDensity (α θ : ℝ) : Measurable (stableDensity α θ) := by
  have hp : Continuous (wavePhase θ) := by unfold wavePhase; fun_prop
  have h : Continuous (wave θ) := ((Complex.continuous_exp.comp hp).sub (continuous_const (y := (1:ℂ)))).sub hp
  exact h.measurable.div (Complex.continuous_ofReal.measurable.comp
    (measurable_id.pow_const _))

theorem continuousOn_stableDensity (α θ : ℝ) : ContinuousOn (stableDensity α θ) (Ioi 0) := by
  have hp : Continuous (wavePhase θ) := by unfold wavePhase; fun_prop
  have h : Continuous (wave θ) := ((Complex.continuous_exp.comp hp).sub (continuous_const (y := (1:ℂ)))).sub hp
  intro x hx
  have hx0 : 0<x := hx
  have hd : ContinuousAt (fun y : ℝ => (y^(1+α):ℝ)) x :=
    continuousAt_id.rpow_const (Or.inl hx0.ne')
  exact (h.continuousAt.div (Complex.continuous_ofReal.continuousAt.comp hd)
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx0 _).ne')).continuousWithinAt

end TaggedStable
