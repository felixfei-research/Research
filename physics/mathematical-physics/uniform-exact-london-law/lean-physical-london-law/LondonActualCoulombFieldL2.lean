import LondonActualInverseFourthTail

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Genuine global L² vector Coulomb field for continuous compactly
supported zero-total vector source, from actual inverse-square far
decay and actual Haar inverse-fourth integrability. -/
theorem actual_london_zero_total_coulomb_memLp
    (hDim:Module.finrank ℝ E=3)(f:E→E)(hf:Continuous f)(hI:Integrable f μ)
    {B R:ℝ}(hB:0≤B)(hR:0<R)(hBound:∀v,‖f v‖≤B)(hSupp:∀v,R≤‖v‖→f v=0)
    (hZero:(∫v,f v ∂μ)=0):
    MemLp (londonShiftedCoulomb μ f) 2 μ:=by
  let F:=londonShiftedCoulomb μ f
  let C0:=B*(8/3:ℝ)*μ.real (closedBall (0:E) 1)+∫v,‖f v‖ ∂μ
  let C1:=2*R*(∫v,‖f v‖ ∂μ)
  let S:=closedBall (0:E) (max 1 (2*R))
  have hC0:0≤C0:=by unfold C0;positivity
  have hC1:0≤C1:=mul_nonneg (by positivity) (integral_nonneg (fun _=>norm_nonneg _))
  have hF:Continuous F:=actual_london_shifted_coulomb_continuous μ hDim f hf hBound hSupp
  have H0(x:E):‖F x‖≤C0:=(actual_london_shifted_coulomb_uniform μ hDim f hf hI hB hBound x).2
  have H1(x:E)(hx:x∈Sᶜ):‖F x‖≤C1*(‖x‖⁻¹)^2:=by
    have hx':max 1 (2*R) < ‖x‖:=by
      have hh:¬dist x (0:E)≤max 1 (2*R):=fun H=>hx (mem_closedBall.mpr H)
      rw [dist_zero_right] at hh
      exact lt_of_not_ge hh
    have Hp:0<‖x‖:=zero_lt_one.trans ((le_max_left _ _).trans_lt hx')
    have hd:2*R≤‖x‖:=(le_max_right _ _).trans hx'.le
    have H:=actual_london_zero_total_gradient_far μ hDim f hf hI hR hBound hSupp hZero x hd
    exact H.trans_eq (by unfold C1;field_simp [Hp.ne'])
  have hS:MeasurableSet S:=measurableSet_closedBall
  have hM:Measurable (fun x=>‖F x‖^2):=hF.norm.measurable.pow_const 2
  have hIn:IntegrableOn (fun x=>‖F x‖^2) S μ:=by
    have H:IntegrableOn (fun _ : E=>C0^2) S μ:=integrableOn_const measure_closedBall_lt_top.ne (by finiteness)
    apply H.mono' hM.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (H0 x) 2
  have hSub:Sᶜ⊆(closedBall (0:E) 1)ᶜ:=by
    apply compl_subset_compl.mpr
    exact closedBall_subset_closedBall (le_max_left _ _)
  have hTail:IntegrableOn (fun x:E=>(‖x‖⁻¹)^4) Sᶜ μ:=
    (actual_london_inverse_fourth_tail_integrable μ hDim).mono_set hSub
  have hOut:IntegrableOn (fun x=>‖F x‖^2) Sᶜ μ:=by
    apply (hTail.const_mul (C1^2)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS.compl] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have H:=pow_le_pow_left₀ (norm_nonneg _) (H1 x hx) 2
    exact H.trans_eq (by ring)
  have hi:Integrable (fun x=>‖F x‖^2) μ:=by simpa only [union_compl_self,integrableOn_univ] using hIn.union hOut
  exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).2 hi

/-- The actual potential of a compact charge density has genuine
inverse-radius far decay. -/
theorem actual_london_charge_potential_far (ρ:E→ℝ)(hρ:Continuous ρ)(hI:Integrable ρ μ)
    {R:ℝ}(hR:0<R)(hSupp:∀v,R≤‖v‖→ρ v=0)(x:E)(hx:2*R≤‖x‖):
    |londonChargePotential μ ρ x|≤(2/‖x‖)*(∫y,‖ρ y‖ ∂μ):=by
  let F:=fun y=>ρ y*londonCoulombKernel x y
  let k:=2/‖x‖
  have hX:0<‖x‖:=by linarith
  have hk:0≤k:=by unfold k;positivity
  have hF:Measurable F:=hρ.measurable.mul (actual_london_coulomb_kernel_measurable x)
  have H(y:E):‖F y‖≤k*‖ρ y‖:=by
    unfold F
    by_cases hy:‖y‖≤R
    · rw [norm_mul,Real.norm_of_nonneg (actual_london_coulomb_kernel_nonneg x y),mul_comm ‖ρ y‖]
      have hd:‖x‖≤‖x-y‖+‖y‖:=by simpa only [sub_add_cancel] using norm_add_le (x-y) y
      have hd':‖x‖/2≤‖x-y‖:=by linarith only [hd,hy,hx]
      have hK:londonCoulombKernel x y≤k:=by
        unfold londonCoulombKernel k
        have H:=inv_anti₀ (by positivity:0<‖x‖/2) hd'
        exact H.trans_eq (by field_simp [hX.ne'])
      exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    · simp [hSupp y (le_of_lt (lt_of_not_ge hy))]
  have hi:Integrable F μ:=(hI.norm.const_mul k).mono' hF.aestronglyMeasurable (Eventually.of_forall H)
  have HB:=integral_mono hi.norm (hI.norm.const_mul k) H
  rw [integral_const_mul] at HB
  exact (norm_integral_le_integral_norm F).trans HB

/-- Actual physical gradient of a smooth compact charge is genuinely
L², because translation invariance gives zero total gradient. -/
theorem actual_london_compact_charge_field_memLp
    (hDim:Module.finrank ℝ E=3)(ρ:E→ℝ)(grad:E→E)
    (hρ:Continuous ρ)(hGrad:Continuous grad)(hDeriv:∀u,HasFDerivAt ρ (innerSL ℝ (grad u)) u)
    (hI:Integrable ρ μ)(hGI:Integrable grad μ)
    {C R:ℝ}(hC:0≤C)(hR:0<R)(hGBound:∀v,‖grad v‖≤C)(hGSupp:∀v,R≤‖v‖→grad v=0):
    MemLp (londonShiftedCoulomb μ grad) 2 μ:=by
  exact actual_london_zero_total_coulomb_memLp μ hDim grad hGrad hGI hC hR hGBound hGSupp
    (actual_london_compact_gradient_integral_zero μ ρ grad hρ hGrad hDeriv hI hGI hC hGBound hGSupp)

#print axioms actual_london_zero_total_coulomb_memLp
#print axioms actual_london_charge_potential_far
#print axioms actual_london_compact_charge_field_memLp
end
end LondonLower
