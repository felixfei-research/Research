import NeutralFrohlichActualLongRadiusDifferenceQuotient

/-! Genuine strong L² radius differentiation of the physical
long field. Difference quotient converges in squared L² distance;
the pointwise derivative holes are exactly Haar-null. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

def longRadiusError (R S:ℝ) (a y:PhysSpace):ℝ :=
  fixedLongRadiusQuotient R S a y-scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y

lemma fixed_long_profile_measurable : Measurable fixedRadialLong :=
  unit_radial_long_measurable _ actual_unit_cutoff_contDiff

lemma scaled_profile_measurable (R c:ℝ) {f:PhysSpace→ℝ} (hf:Measurable f) (a:PhysSpace):
    Measurable (scaledShortProfile R c f a) := by
  unfold scaledShortProfile
  exact (hf.comp (by fun_prop : Measurable (fun y:PhysSpace=>R⁻¹ • (y-a)))).const_mul _

lemma long_radius_error_measurable (R S:ℝ) (a:PhysSpace) :
    Measurable (longRadiusError R S a) := by
  unfold longRadiusError fixedLongRadiusQuotient
  exact (((scaled_profile_measurable _ _ fixed_long_profile_measurable _).sub
    (scaled_profile_measurable _ _ fixed_long_profile_measurable _)).div_const _).sub
    (scaled_profile_measurable _ _ fixed_long_derivative_measurable _)

theorem actual_long_radius_error_dom (R S:ℝ) (hR:0<R)
    (hlo:R/2≤S) (hhi:S≤2*R) (hne:S≠R) (a y:PhysSpace):
    |longRadiusError R S a y|^2≤
      (Metric.closedBall a (2*R)).indicator (fun _=>(2*fixedLongQuotientConst R)^2) y := by
  have hQ:=actual_long_radius_quotient_dominated R S hR hlo hhi hne a y
  have hD:=actual_long_radius_derivative_dominated R hR a y
  have h := abs_sub (fixedLongRadiusQuotient R S a y)
    (scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y)
  change |longRadiusError R S a y|≤_ at h
  by_cases hy:y∈Metric.closedBall a (2*R)
  · rw [indicator_of_mem hy] at hQ hD ⊢
    apply pow_le_pow_left₀ (abs_nonneg _)
    linarith only [h,hQ,hD]
  · rw [indicator_of_notMem hy] at hQ hD ⊢
    have hh : |longRadiusError R S a y|=0:=le_antisymm (by linarith only [h,hQ,hD]) (abs_nonneg _)
    rw [hh,zero_pow (by decide : 2≠0)]

theorem actual_long_radius_error_tendsto (R:ℝ) (hR:0<R) (a:PhysSpace):
    ∀ᵐ y:PhysSpace ∂volume,Tendsto (fun S=>longRadiusError R S a y) (𝓝[≠] R) (𝓝 0) := by
  filter_upwards [actual_fixed_long_radius_derivative_ae R hR a] with y hy
  have hh:=hasDerivAt_iff_tendsto_slope.mp hy
  have hq : Tendsto (fun S=>fixedLongRadiusQuotient R S a y) (𝓝[≠] R)
      (𝓝 (scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y)) := by
    simpa [fixedLongRadiusQuotient,slope_fun_def_field] using hh
  unfold longRadiusError
  have h := hq.sub_const (scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a y)
  rw [sub_self] at h
  exact h

theorem actual_long_radius_strong_L2_derivative (R:ℝ) (hR:0<R) (a:PhysSpace):
    Tendsto (fun S=>∫ y,‖longRadiusError R S a y‖^2) (𝓝[≠] R) (𝓝 0) := by
  let K:=Metric.closedBall a (2*R)
  let M (y:PhysSpace):ℝ:=K.indicator (fun _=>(2*fixedLongQuotientConst R)^2) y
  have hM:Integrable M volume:= (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const ((isCompact_closedBall a (2*R)).measure_ne_top))
  have hF : ∀ᶠ S in 𝓝[≠] R,AEStronglyMeasurable (fun y=>‖longRadiusError R S a y‖^2) volume :=
    Eventually.of_forall fun S=>(long_radius_error_measurable R S a).norm.pow_const 2 |>.aestronglyMeasurable
  have hnear:∀ᶠ S in 𝓝[≠] R,R/2≤S ∧ S≤2*R ∧ S≠R:=by
    have h1 : ∀ᶠ S in 𝓝[≠] R,R/2<S := (lt_mem_nhds (show R/2<R by linarith)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ S in 𝓝[≠] R,S<2*R := (gt_mem_nhds (show R<2*R by linarith)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ S in 𝓝[≠] R,S≠R:=eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx=>hx)
    filter_upwards [h1,h2,h3] with S h1 h2 h3
    exact ⟨h1.le,h2.le,h3⟩
  have hDom : ∀ᶠ S in 𝓝[≠] R,∀ᵐ y:PhysSpace ∂volume,‖‖longRadiusError R S a y‖^2‖≤M y :=
    hnear.mono fun S hS=>Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
      exact actual_long_radius_error_dom R S hR hS.1 hS.2.1 hS.2.2 a y
  have hlim : ∀ᵐ y:PhysSpace ∂volume,Tendsto (fun S=>‖longRadiusError R S a y‖^2) (𝓝[≠] R) (𝓝 ((fun _:PhysSpace=>0:PhysSpace→ℝ) y)) :=
    (actual_long_radius_error_tendsto R hR a).mono fun y hy=>by simpa using hy.norm.pow 2
  have h := tendsto_integral_filter_of_dominated_convergence M hF hDom hM hlim
  simpa using h

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_long_radius_error_dom
#print axioms NeutralFrohlichGram.actual_long_radius_error_tendsto
#print axioms NeutralFrohlichGram.actual_long_radius_strong_L2_derivative
