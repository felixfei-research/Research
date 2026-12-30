import ASEP1DWeakL2BoundedTest
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def realClip (M x:ℝ):ℝ:=max (-M) (min M x)
theorem realClip_measurable (M:ℝ):Measurable (realClip M):=measurable_const.max (measurable_const.min measurable_id)
theorem realClip_bound (M:ℝ) (hM:0≤M) (x:ℝ):|realClip M x|≤M:=by unfold realClip;rw [abs_le];exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
theorem realClip_tail (n:ℕ) (x:ℝ):
    |x-realClip (((n:ℝ)+1)^2) x|≤|x|^(3/2:ℝ)/((n:ℝ)+1):=by
  let a:ℝ:=(n:ℝ)+1
  have ha:0<a:=by unfold a;positivity
  change |x-realClip (a^2) x|≤_
  by_cases hx:|x|≤a^2
  · rw [abs_le] at hx
    rw [realClip,min_eq_right hx.2,max_eq_right hx.1,sub_self,abs_zero]
    positivity
  · have hX:a^2 < |x|:=lt_of_not_ge hx
    have hR:a≤Real.sqrt |x|:=(Real.le_sqrt ha.le (abs_nonneg _)).mpr hX.le
    have hb:|x-realClip (a^2) x|≤|x|:=by
      unfold realClip
      by_cases h:x≤a^2
      · rw [min_eq_right h]
        by_cases h':-a^2≤x
        · rw [max_eq_right h',sub_self,abs_zero];positivity
        · rw [max_eq_left (le_of_not_ge h'),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
          linarith [sq_nonneg a]
      · rw [min_eq_left (le_of_not_ge h),max_eq_right (by nlinarith [sq_nonneg a]),abs_of_nonneg (by linarith),abs_of_nonneg (by nlinarith [sq_nonneg a])]
        linarith [sq_nonneg a]
    apply hb.trans
    rw [le_div_iff₀ ha,show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add (lt_of_le_of_lt (sq_nonneg a) hX),Real.rpow_one,←Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
theorem realClip_integral_tail {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (u:Lp ℝ 2 μ) (n:ℕ):
    (∫x,|u x-realClip (((n:ℝ)+1)^2) (u x)|∂μ)≤(∫x,|u x|^(3/2:ℝ)∂μ)/((n:ℝ)+1):=by
  have hF:Integrable (u:α→ℝ) μ:=(Lp.memLp u).integrable (by norm_num)
  have hc:Integrable (fun x=>realClip (((n:ℝ)+1)^2) (u x)) μ:=Integrable.of_bound ((realClip_measurable _).comp (Lp.stronglyMeasurable u).measurable).stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact realClip_bound _ (by positivity) _)
  have hR:Integrable (fun x=>|u x|^(3/2:ℝ)) μ:=by
    have H:=((Lp.memLp u).mono_exponent (show ENNReal.ofReal (3/2:ℝ)≤2 by norm_num)).integrable_norm_rpow'
    simpa only [ENNReal.toReal_ofReal (by norm_num:0≤(3/2:ℝ)),Real.norm_eq_abs] using H
  rw [←integral_div]
  exact integral_mono (hF.sub hc).abs (hR.div_const _) (fun x=>realClip_tail n (u x))
theorem Lp_two_rpow_integral_bound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (u:Lp ℝ 2 μ) (r:ℝ) (hr:0<r) (hr2:r≤2)
    (K:ENNReal) (hK:K≠⊤) (hU:(∫⁻x,‖u x‖ₑ^r∂μ)≤K):
    (∫x,|u x|^r∂μ)≤K.toReal:=by
  have hI:Integrable (fun x=>|u x|^r) μ:=by
    have hR:ENNReal.ofReal r≤2:=(ENNReal.ofReal_le_iff_le_toReal (by norm_num:(2:ENNReal)≠⊤)).mpr (by simpa using hr2)
    have H:=((Lp.memLp u).mono_exponent hR).integrable_norm_rpow'
    simpa only [ENNReal.toReal_ofReal hr.le,Real.norm_eq_abs] using H
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x=>Real.rpow_nonneg (abs_nonneg _) _) hI.aestronglyMeasurable]
  apply ENNReal.toReal_mono hK
  convert hU using 1
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]
#print axioms realClip_measurable
#print axioms realClip_bound
#print axioms realClip_tail
#print axioms realClip_integral_tail
#print axioms Lp_two_rpow_integral_bound
end
end ASEP1D
