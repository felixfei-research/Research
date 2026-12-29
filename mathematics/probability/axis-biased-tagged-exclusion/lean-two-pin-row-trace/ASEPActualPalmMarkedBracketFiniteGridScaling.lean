import ASEPActualPalmMarkedBracketMonotoneGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmBracketScaledTimeL1 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (B:NNReal→Ω→ℝ) (c:ℝ) (h0:∀ᵐa∂μ,B 0 a=0)
    (hL:Tendsto (fun T:ℝ=>∫a,|T⁻¹*B T.toNNReal a-c| ∂μ) atTop (𝓝 0)) (s:NNReal):
    Tendsto (fun T:ℝ=>∫a,|T⁻¹*B ((T*(s:ℝ)).toNNReal) a-c*(s:ℝ)| ∂μ) atTop (𝓝 0):=by
  by_cases hs:s=0
  · subst s
    apply tendsto_const_nhds.congr'
    filter_upwards [] with T
    simp only [NNReal.coe_zero,mul_zero,Real.toNNReal_zero,sub_zero]
    rw [integral_congr_ae (g:=fun _=>0)]
    · simp
    · filter_upwards [h0] with a ha
      rw [ha,mul_zero,abs_zero]
  · have hs':0<(s:ℝ):=by exact_mod_cast pos_iff_ne_zero.mpr hs
    have hT:Tendsto (fun T:ℝ=>T*(s:ℝ)) atTop atTop:=by simpa only [mul_comm] using tendsto_id.const_mul_atTop hs'
    have H:= (hL.comp hT).const_mul (s:ℝ)
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    change (s:ℝ)*(∫a,|(T*(s:ℝ))⁻¹*B ((T*(s:ℝ)).toNNReal) a-c| ∂μ)=_
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [←show |(s:ℝ)*((T*(s:ℝ))⁻¹*B ((T*(s:ℝ)).toNNReal) a-c)|=(s:ℝ)*|((T*(s:ℝ))⁻¹*B ((T*(s:ℝ)).toNNReal) a-c)| by rw [abs_mul,abs_of_nonneg hs'.le]]
    congr 1
    field_simp
#print axioms actualPalmBracketScaledTimeL1
end
end ASEPTwoPin
