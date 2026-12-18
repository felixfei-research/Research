import TFIMLocalGradientSetup
namespace SignedTFIM
open MeasureTheory
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I]

theorem localDistributionalLap_closedGradient_of_localSource
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (u a c : E → ℝ) (U : Set E) (hOpen : IsOpen U)
    (hBound : IsCompact (closure U)) (um : Measurable u) (am : Measurable a)
    (hu : LocallyIntegrable u μ)
    (iU : Integrable (fun x => (u x)^2) μ)
    (iA : IntegrableOn (fun x => (a x)^2) (closure U) μ)
    (hP : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, u y * negCoordinateLap b φ y ∂μ) = ∫ y, a y * φ y ∂μ)
    (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c) (hcu : tsupport c ⊆ U) :
    ∃ G : Lp (EuclideanSpace ℝ I) 2 μ,
      WithLp.toLp 2 ((cutoffLocalValue_memLp μ c u hc.continuous hcc um iU).toLp (c*u),G) ∈
        (LinearMap.range (scaledEnergyGraph (testValueLp (μ := μ)) (testGradLp (μ := μ) b) 1)).topologicalClosure := by
  let v := U.indicator a
  have hsq : (fun x => (v x)^2) = U.indicator (fun x => (a x)^2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [v, hx]
  have iV : Integrable (fun x => (v x)^2) μ := by
    rw [hsq,integrable_indicator_iff hOpen.measurableSet]
    exact iA.mono_set subset_closure
  letI : IsFiniteMeasure (μ.restrict (closure U)) :=
    ⟨by simpa using hBound.measure_lt_top (μ := μ)⟩
  have iA₁ : IntegrableOn a (closure U) μ :=
    ((integrable_const (1:ℝ)).add iA).mono' am.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => by
      change ‖a y‖ ≤ 1+(a y)^2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|a y|-1), sq_abs (a y)]))
  have iV₁ : Integrable v μ :=
    (integrable_indicator_iff hOpen.measurableSet).2 (iA₁.mono_set subset_closure)
  refine localDistributionalLap_closedGradient μ b u v c U hOpen um
    (am.indicator hOpen.measurableSet) hu iV₁.locallyIntegrable iU iV ?_ hc hcc hcu
  intro φ hφ hcφ hφU
  rw [hP φ hφ hcφ hφU]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · simp [v, hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h)),mul_zero,mul_zero]

#print axioms localDistributionalLap_closedGradient_of_localSource

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem compactSquare_integrable_mul_continuous (μ : Measure E) (u p : E → ℝ)
    (um : Measurable u) (hp : Continuous p) (iU : Integrable (fun x => (u x)^2) μ)
    (K : Set E) (hK : IsCompact K) :
    IntegrableOn (fun x => (p x*u x)^2) K μ := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image (hp.pow 2).continuousOn
  apply (iU.integrableOn.const_mul (max 0 C)).mono'
    ((hp.measurable.mul um).pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  change ‖(p x*u x)^2‖ ≤ max 0 C*(u x)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
  exact mul_le_mul_of_nonneg_right ((hC ⟨x,hx,rfl⟩).trans (le_max_right ..)) (sq_nonneg _)

#print axioms compactSquare_integrable_mul_continuous
end SignedTFIM
