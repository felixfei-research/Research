import NeutralFrohlichActualCutoffSecondDerivative
import NeutralFrohlichActualFixedRadialFrame

/-! Actual bounded unit long-field radius derivative profile
supported on the annular transition. Its scale trace is finite
and the physical radius derivative is identified almost everywhere. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

def fixedRadialLongDerivative (z:PhysSpace):ℝ :=
  coulombPrefactor*(6*deriv actualUnitCutoff (‖z‖^2)+4*‖z‖^2*cutoffSecond (‖z‖^2))

theorem fixed_long_derivative_measurable : Measurable fixedRadialLongDerivative := by
  unfold fixedRadialLongDerivative
  have h0:=((actual_unit_cutoff_contDiff.continuous_deriv le_rfl).comp (continuous_norm.pow 2)).measurable (α:=PhysSpace)
  have h1:=cutoff_second_measurable.comp (continuous_norm.pow 2).measurable (α:=PhysSpace)
  exact ((h0.const_mul _).add ((continuous_norm.pow 2).measurable.const_mul _ |>.mul h1)).const_mul _

theorem fixed_long_derivative_support (z:PhysSpace) (hz:1≤‖z‖):fixedRadialLongDerivative z=0 := by
  have ht:cutoffB<‖z‖^2:=by unfold cutoffB;nlinarith only [hz,sq_nonneg (‖z‖-1)]
  have htail : ∀ t>cutoffB,actualUnitCutoff t=0:=fun t h=>actual_unit_cutoff_right t h.le
  simp [fixedRadialLongDerivative,cutoff_deriv_zero_on_open_tail _ _ 0 htail ht,cutoff_second_exterior _ ht.le]

theorem fixed_long_derivative_bound (z:PhysSpace) : |fixedRadialLongDerivative z|≤
    coulombPrefactor*10*cutoffMass⁻¹ := by
  have hc:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  by_cases h:‖z‖≤1
  · unfold fixedRadialLongDerivative
    rw [abs_mul,abs_of_nonneg hc,show coulombPrefactor*10*cutoffMass⁻¹=coulombPrefactor*(10*cutoffMass⁻¹) by ring]
    apply mul_le_mul_of_nonneg_left _ hc
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(6:ℝ)),abs_of_nonneg (by norm_num : 0≤(4:ℝ)),
      abs_of_nonneg (sq_nonneg ‖z‖)]
    have h1:=actual_unit_cutoff_deriv_bounded (‖z‖^2)
    have h2:=cutoff_second_abs_bound (‖z‖^2)
    have h3:‖z‖^2≤1:=by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
    have h4:=mul_le_mul h3 h2 (abs_nonneg _) (by norm_num : 0≤(1:ℝ))
    nlinarith only [h1,h4]
  · rw [fixed_long_derivative_support z (le_of_lt (lt_of_not_ge h)),abs_zero]
    exact mul_nonneg (by positivity) (inv_nonneg.mpr cutoff_mass_pos.le)

theorem fixed_long_derivative_sq_integrable : Integrable (fun z=>‖fixedRadialLongDerivative z‖^2) volume := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  let C:=coulombPrefactor*10*cutoffMass⁻¹
  have hI : IntegrableOn (fun _ :PhysSpace=>C^2) K volume :=
    integrableOn_const ((IsCompact.measure_lt_top (μ:=volume) (isCompact_closedBall (0:PhysSpace) 1)).ne)
  apply ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 hI).mono'
    (fixed_long_derivative_measurable.norm.pow_const 2).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  by_cases hz:z∈K
  · rw [indicator_of_mem hz,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (fixed_long_derivative_bound z) 2
  · have h:1≤‖z‖:=le_of_lt (lt_of_not_ge (show ¬‖z‖≤1 from fun hy=>hz (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hy)))
    rw [indicator_of_notMem hz,fixed_long_derivative_support z h,norm_zero,zero_pow (by decide : 2≠0)]

theorem actual_fixed_long_radius_trace (R:ℝ) (hR:0<R) (a:PhysSpace) :
    Integrable (fun y=>‖scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y‖^2) volume ∧
      (∫ y,‖scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y‖^2)=
        (R⁻¹)^3*(∫ z,‖fixedRadialLongDerivative z‖^2) :=
  ⟨actual_scaled_profile_sq_integrable _ _ hR _ fixed_long_derivative_sq_integrable a,
    actual_short_L_derivative_sq_scale _ hR _ a⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.fixed_long_derivative_measurable
#print axioms NeutralFrohlichGram.fixed_long_derivative_support
#print axioms NeutralFrohlichGram.fixed_long_derivative_bound
#print axioms NeutralFrohlichGram.fixed_long_derivative_sq_integrable
#print axioms NeutralFrohlichGram.actual_fixed_long_radius_trace
