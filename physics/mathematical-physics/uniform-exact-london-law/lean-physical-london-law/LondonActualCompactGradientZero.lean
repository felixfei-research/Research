import LondonActualSignedPotentialField

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- A genuine compactly supported smooth charge has zero total
gradient. Derive this by differentiating the actual translation
invariant charge integral, not an assumed integration by parts. -/
theorem actual_london_compact_gradient_integral_zero
    (ρ:E→ℝ)(grad:E→E)(hρ:Continuous ρ)(hGrad:Continuous grad)
    (hDeriv:∀x,HasFDerivAt ρ (innerSL ℝ (grad x)) x)
    (hI:Integrable ρ μ)(hGI:Integrable grad μ)
    {C R:ℝ}(hC:0≤C)(hGBound:∀v,‖grad v‖≤C)
    (hGSupp:∀v,R≤‖v‖→grad v=0):
    (∫z,grad z ∂μ)=0:=by
  have hZero(v:E):(∫z,inner ℝ (grad z) v ∂μ)=0:=by
    let A:=fun a:ℝ=>fun z:E=>ρ (a • v+z)
    let A':=fun a:ℝ=>fun z:E=>inner ℝ (grad (a • v+z)) v
    let S:=closedBall (0:E) (R+‖v‖+2)
    let bd:=S.indicator (fun _=>C*‖v‖)
    have hSm:MeasurableSet S:=measurableSet_closedBall
    have hm(a:ℝ):AEStronglyMeasurable (A a) μ:=by
      unfold A
      exact (hρ.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    have hmi:Integrable (A 0) μ:=by simpa [A] using hI
    have hm':AEStronglyMeasurable (A' 0) μ:=by unfold A';fun_prop
    have hbi:Integrable bd μ:=(integrable_indicator_iff hSm).mpr (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
    have hbd:∀ᵐ z ∂μ,∀a∈ball (0:ℝ) 1,‖A' a z‖≤bd z:=by
      apply Eventually.of_forall
      intro z a ha
      by_cases hz:z∈S
      · rw [show bd z=C*‖v‖ by unfold bd;rw [indicator_of_mem hz]]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hGBound _) (norm_nonneg _))
      · have H:R+‖v‖+2<‖z‖:=by
          have hn:¬dist z (0:E)≤R+‖v‖+2:=fun H=>hz (mem_closedBall.mpr H)
          rw [dist_zero_right] at hn
          exact lt_of_not_ge hn
        have ha1:|a|<1:=by simpa [dist_zero_right,Real.norm_eq_abs] using ha
        have ha2:‖a • v‖≤‖v‖:=by
          rw [norm_smul,Real.norm_eq_abs]
          simpa using mul_le_mul_of_nonneg_right ha1.le (norm_nonneg v)
        have H1:‖z‖≤‖a • v+z‖+‖a • v‖:=by
          simpa only [add_sub_cancel_left] using norm_sub_le (a • v+z) (a • v)
        unfold A' bd
        rw [hGSupp _ (by linarith only [H,ha2,H1]),inner_zero_left,norm_zero,indicator_of_notMem hz]
    have hdiff:∀ᵐ z ∂μ,∀a∈ball (0:ℝ) 1,HasDerivAt (fun q=>A q z) (A' a z) a:=by
      apply Eventually.of_forall
      intro z a _
      have hLine:HasDerivAt (fun q:ℝ=>q • v+z) v a:=by
        simpa using ((hasDerivAt_id a).smul_const v).add_const z
      exact (hDeriv _).comp_hasDerivAt a hLine
    have D:HasDerivAt (fun a=>∫z,A a z ∂μ) (∫z,A' 0 z ∂μ) 0:=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num:0<(1:ℝ))
        (Eventually.of_forall hm) hmi hm' hbd hbi hdiff).2
    have hConst:(fun a:ℝ=>∫z,A a z ∂μ)=fun _=>∫z,ρ z ∂μ:=by
      funext a
      exact integral_add_left_eq_self (a • v) (μ:=μ) (f:=ρ)
    rw [hConst] at D
    have H:=D.unique (hasDerivAt_const (0:ℝ) (∫z,ρ z ∂μ))
    simpa [A'] using H
  let G:=∫z,grad z ∂μ
  have H:(∫z,inner ℝ (grad z) G ∂μ)=inner ℝ G G:=by
    have H1: (∫z,inner ℝ G (grad z) ∂μ)=inner ℝ G (∫z,grad z ∂μ):=
      (innerSL ℝ G).integral_comp_comm hGI
    simpa [real_inner_comm] using H1
  have h:=hZero G
  rw [H,real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (by nlinarith only [h,norm_nonneg G])

#print axioms actual_london_compact_gradient_integral_zero
end
end LondonLower
