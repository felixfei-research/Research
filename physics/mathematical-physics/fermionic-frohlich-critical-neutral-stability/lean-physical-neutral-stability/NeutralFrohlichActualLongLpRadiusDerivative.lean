import NeutralFrohlichActualLongStrongRadiusDerivative

/-! Actual derivative in the physical real L² Hilbert space, not
merely pointwise or squared-distance convergence. The arbitrary
nonpositive-radius extension is never used near a positive radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace NeutralFrohlichGram

abbrev PhysicalFieldL2 := Lp ℝ 2 (volume : Measure PhysSpace)

lemma fixed_long_memLp (R:ℝ) (hR:0<R) (a:PhysSpace):
    MemLp (scaledShortProfile R ((R⁻¹)^2) fixedRadialLong a) 2 volume := by
  obtain ⟨hχ,hleft,hright,hχb,hD,hDb⟩:=actual_unit_cutoff_properties
  exact (memLp_two_iff_integrable_sq_norm (scaled_profile_measurable _ _ fixed_long_profile_measurable _).aestronglyMeasurable).mpr
    (actual_scaled_profile_sq_integrable _ _ hR _ (actual_unit_radial_long_sq_integrable _ hχ hleft hright hχb _ hD hDb) a)

lemma fixed_long_derivative_memLp (R:ℝ) (hR:0<R) (a:PhysSpace):
    MemLp (scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (scaled_profile_measurable _ _ fixed_long_derivative_measurable _).aestronglyMeasurable).mpr
    (actual_fixed_long_radius_trace R hR a).1

def fixedLongLp (a:PhysSpace) (R:ℝ):PhysicalFieldL2 :=
  if hR:0<R then (fixed_long_memLp R hR a).toLp _ else 0

def fixedLongDerivativeLp (a:PhysSpace) (R:ℝ):PhysicalFieldL2 :=
  if hR:0<R then (fixed_long_derivative_memLp R hR a).toLp _ else 0

lemma fixedLongLp_coe (a:PhysSpace) (R:ℝ)(hR:0<R):
    (fixedLongLp a R) =ᵐ[volume] (scaledShortProfile R ((R⁻¹)^2) fixedRadialLong a) := by
  unfold fixedLongLp
  rw [dif_pos hR]
  exact MemLp.coeFn_toLp _

lemma fixedLongDerivativeLp_coe (a:PhysSpace) (R:ℝ)(hR:0<R):
    fixedLongDerivativeLp a R =ᵐ[volume] scaledShortProfile R ((R⁻¹)^3) fixedRadialLongDerivative a := by
  unfold fixedLongDerivativeLp
  rw [dif_pos hR]
  exact MemLp.coeFn_toLp _

theorem actual_long_Lp_slope_distance (R S:ℝ) (hR:0<R) (hS:0<S) (a:PhysSpace):
    ‖slope (fixedLongLp a) R S-fixedLongDerivativeLp a R‖^2 =∫ y,‖longRadiusError R S a y‖^2 := by
  let F:PhysicalFieldL2 := ((S-R)⁻¹) • (fixedLongLp a S-fixedLongLp a R)-fixedLongDerivativeLp a R
  change ‖F‖^2=_
  have he: F =ᵐ[volume] longRadiusError R S a := by
    have hsub := Lp.coeFn_sub (((S-R)⁻¹) • (fixedLongLp a S-fixedLongLp a R)) (fixedLongDerivativeLp a R)
    have hsmul := Lp.coeFn_smul ((S-R)⁻¹) (fixedLongLp a S-fixedLongLp a R)
    have hdiff := Lp.coeFn_sub (fixedLongLp a S) (fixedLongLp a R)
    filter_upwards [hsub,hsmul,hdiff,fixedLongLp_coe a R hR,fixedLongLp_coe a S hS,
      fixedLongDerivativeLp_coe a R hR] with y hy1 hy2 hy3 hyR hyS hyD
    change (((S-R)⁻¹) • (fixedLongLp a S-fixedLongLp a R)-fixedLongDerivativeLp a R) y=_
    rw [hy1]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hy2 hy3 ⊢
    rw [hy2,hy3,hyR,hyS,hyD]
    unfold longRadiusError fixedLongRadiusQuotient
    ring
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [real_inner_self_eq_norm_sq,hy]

theorem actual_fixed_long_Lp_radius_hasDerivAt (R:ℝ) (hR:0<R) (a:PhysSpace):
    HasDerivAt (fixedLongLp a) (fixedLongDerivativeLp a R) R := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnear:∀ᶠ S in 𝓝[≠] R,0<S:=(lt_mem_nhds hR).filter_mono nhdsWithin_le_nhds
  have h := actual_long_radius_strong_L2_derivative R hR a
  have hnorm : Tendsto (fun S=>Real.sqrt (∫ y,‖longRadiusError R S a y‖^2)) (𝓝[≠] R) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h)
  apply hnorm.congr'
  filter_upwards [hnear] with S hS
  rw [←actual_long_Lp_slope_distance R S hR hS a,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_long_Lp_slope_distance
#print axioms NeutralFrohlichGram.actual_fixed_long_Lp_radius_hasDerivAt
