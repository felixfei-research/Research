import NeutralFrohlichActualShortWeakTranslation

/-! Direct weak differentiation of the actual short vector in radius.
The derivative is regular and has compact support; the singular
profile itself is only assumed L¹ for the differentiation step. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

theorem actual_fixed_D_uniform_bound (l:Fin 3) (z:PhysSpace):
    ‖fixedRadialD l z‖ ≤ 2*coulombPrefactor*cutoffMass⁻¹ := by
  have hC:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hD:0≤cutoffMass⁻¹:=inv_nonneg.mpr cutoff_mass_pos.le
  by_cases hz:1≤‖z‖
  · rw [show fixedRadialD l z=0 from unit_radial_D_exterior_zero _
      actual_unit_cutoff_properties.2.2.1 l z hz,norm_zero]
    exact mul_nonneg (by linarith only [hC]) hD
  have hh:‖z‖≤1:=le_of_lt (lt_of_not_ge hz)
  unfold fixedRadialD unitRadialD
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonpos (show -2*coulombPrefactor≤0 by linarith only [hC])]
  have h1:=actual_unit_cutoff_deriv_bounded (‖z‖^2)
  have h2:|⟪physBasis l,z⟫|≤1:=(physBasis_inner_abs l z).trans hh
  calc
    _≤(2*coulombPrefactor*cutoffMass⁻¹)*1:=mul_le_mul
      (by linarith only [mul_le_mul_of_nonneg_left h1 (show 0≤2*coulombPrefactor by linarith only [hC])])
      h2 (abs_nonneg _) (mul_nonneg (by linarith only [hC]) hD)
    _=_:=by ring

theorem actual_short_radius_weak_pairing (R:ℝ) (hR:0<R) (a:PhysSpace)
    (l:Fin 3) (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) (hc:HasCompactSupport φ):
    Integrable (fun y=>scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) a y*φ y) volume ∧
    HasDerivAt (fun r:ℝ=>∫ y,scaledShortProfile r r⁻¹ (fixedRadialH l) a y*φ y)
      (∫ y,scaledShortProfile R ((R⁻¹)^2) (fixedRadialD l) a y*φ y) R := by
  obtain ⟨C,hC,hφb,_⟩:=actual_compact_test_global_bounds φ hφ hc
  let K:=closedBall a (2*R)
  let B:=8*coulombPrefactor*cutoffMass⁻¹/(R^2)*C
  let F:=fun (r:ℝ) (y:PhysSpace)=>scaledShortProfile r r⁻¹ (fixedRadialH l) a y*φ y
  let F':=fun (r:ℝ) (y:PhysSpace)=>scaledShortProfile r ((r⁻¹)^2) (fixedRadialD l) a y*φ y
  let b:=K.indicator (fun _=>B)
  have hbb:Integrable b volume := by
    apply (integrable_indicator_iff measurableSet_closedBall).2
    exact integrableOn_const (isCompact_closedBall a (2*R)).measure_ne_top
  have hM:∀ r,AEStronglyMeasurable (F r) volume := by
    intro r
    exact (((unit_radial_H_measurable _ actual_unit_cutoff_contDiff l).comp
      (by fun_prop : Measurable (fun y:PhysSpace=>r⁻¹•(y-a)))).const_mul r⁻¹ |>.mul
      hφ.continuous.measurable).aestronglyMeasurable
  have hMD:∀ r,AEStronglyMeasurable (F' r) volume := by
    intro r
    exact (((unit_radial_D_measurable _ actual_unit_cutoff_contDiff l).comp
      (by fun_prop : Measurable (fun y:PhysSpace=>r⁻¹•(y-a)))).const_mul ((r⁻¹)^2) |>.mul
      hφ.continuous.measurable).aestronglyMeasurable
  have hf:Integrable (fun y=>scaledShortProfile R R⁻¹ (fixedRadialH l) a y) volume :=
    (translated_physical_scale_integrable R hR _ (actual_fixed_H_integrable l) a).const_mul _
  have hF0:Integrable (F R) volume := by
    apply (hf.norm.const_mul C).mono' (hM R)
    apply Eventually.of_forall
    intro y
    rw [show F R y=scaledShortProfile R R⁻¹ (fixedRadialH l) a y*φ y from rfl,norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  have hlow(r:ℝ)(hr:r∈ball R (R/2)):R/2<r := by
    have h:=abs_lt.mp (show |r-R|<R/2 from by simpa [mem_ball,Real.dist_eq] using hr)
    linarith only [h.1]
  have hhigh(r:ℝ)(hr:r∈ball R (R/2)):r≤2*R := by
    have h:=abs_lt.mp (show |r-R|<R/2 from by simpa [mem_ball,Real.dist_eq] using hr)
    linarith only [h.2,hR]
  have hDom : ∀ᵐ y ∂(volume:Measure PhysSpace),∀ r∈ball R (R/2),‖F' r y‖≤b y := by
    apply Eventually.of_forall
    intro y r hr
    have hpos:0<r:=lt_trans (by positivity : 0<R/2) (hlow r hr)
    by_cases hy:y∈K
    · rw [show b y=B from indicator_of_mem hy _]
      have hq: (r⁻¹)^2≤4/(R^2) := by
        have hi : r⁻¹≤(R/2)⁻¹:=inv_anti₀ (by positivity) (hlow r hr).le
        refine (pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hi 2).trans_eq ?_
        field_simp [hR.ne'];ring
      unfold F' scaledShortProfile B
      rw [norm_mul,norm_mul,Real.norm_eq_abs ((r⁻¹)^2),abs_of_nonneg (sq_nonneg _)]
      have h1:=mul_le_mul hq (actual_fixed_D_uniform_bound l (r⁻¹•(y-a))) (norm_nonneg _) (by positivity)
      have hc0:0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
      have hD0:0≤cutoffMass⁻¹:=inv_nonneg.mpr cutoff_mass_pos.le
      have h2:=mul_le_mul h1 (hφb y) (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by linarith only [hc0]) hD0))
      exact h2.trans_eq (by ring)
    · have hout:y∉ball a r:=by
        intro h
        exact hy (mem_closedBall.mpr ((mem_ball.mp h).le.trans (hhigh r hr)))
      have hh:=actual_scaled_profile_support r ((r⁻¹)^2) hpos (fixedRadialD l)
        (unit_radial_D_exterior_zero _ actual_unit_cutoff_properties.2.2.1 l) a y hout
      rw [show b y=0 from indicator_of_notMem hy _,show F' r y=0 from by unfold F';rw [hh,zero_mul],norm_zero]
  have hDiff : ∀ᵐ y ∂(volume:Measure PhysSpace),∀ r∈ball R (R/2),
      HasDerivAt (fun t=>F t y) (F' r y) r := by
    apply Eventually.of_forall
    intro y r hr
    exact (actual_fixed_radial_radius_derivative l r (lt_trans (by positivity) (hlow r hr)) a y).mul_const (φ y)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (by positivity : 0<R/2)
    (Eventually.of_forall hM) hF0 (hMD R) hDom hbb hDiff

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_fixed_D_uniform_bound
#print axioms NeutralFrohlichGram.actual_short_radius_weak_pairing
