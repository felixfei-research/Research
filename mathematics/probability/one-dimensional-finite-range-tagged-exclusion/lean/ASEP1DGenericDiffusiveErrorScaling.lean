import ASEP1DPhysicalTerminalL2Data
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem genericDiffusiveL2Error_add {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F G H:NNReal→Ω→ℝ) (hF:∀t,MemLp (F t) 2 μ) (hG:∀t,MemLp (G t) 2 μ) (hH:∀t,MemLp (H t) 2 μ)
    (hFG:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(F T ω-G T ω)^2∂μ)) atTop (𝓝 0))
    (hGH:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(G T ω-H T ω)^2∂μ)) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(F T ω-H T ω)^2∂μ)) atTop (𝓝 0):=by
  have HB:Tendsto (fun T:NNReal=>2*((T:ℝ)⁻¹*(∫ω,(F T ω-G T ω)^2∂μ))+2*((T:ℝ)⁻¹*(∫ω,(G T ω-H T ω)^2∂μ))) atTop (𝓝 0):=by simpa using (hFG.const_mul 2).add (hGH.const_mul 2)
  apply squeeze_zero (fun T=>mul_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _)) (integral_nonneg fun _=>sq_nonneg _)) _ HB
  intro t
  have hA:Integrable (fun ω=>(F t ω-G t ω)^2) μ:=(memLp_two_iff_integrable_sq ((hF t).sub (hG t)).aestronglyMeasurable).mp ((hF t).sub (hG t))
  have hB:Integrable (fun ω=>(G t ω-H t ω)^2) μ:=(memLp_two_iff_integrable_sq ((hG t).sub (hH t)).aestronglyMeasurable).mp ((hG t).sub (hH t))
  have hD:Integrable (fun ω=>(F t ω-H t ω)^2) μ:=(memLp_two_iff_integrable_sq ((hF t).sub (hH t)).aestronglyMeasurable).mp ((hF t).sub (hH t))
  have J: (∫ω,(F t ω-H t ω)^2∂μ)≤ ∫ω,2*(F t ω-G t ω)^2+2*(G t ω-H t ω)^2∂μ:=by
    apply integral_mono hD ((hA.const_mul 2).add (hB.const_mul 2))
    intro ω
    change (F t ω-H t ω)^2≤2*(F t ω-G t ω)^2+2*(G t ω-H t ω)^2
    nlinarith [sq_nonneg (F t ω-2*G t ω+H t ω)]
  rw [integral_add (hA.const_mul 2) (hB.const_mul 2),integral_const_mul,integral_const_mul] at J
  nlinarith [mul_le_mul_of_nonneg_left J (inv_nonneg.mpr (NNReal.coe_nonneg t))]
theorem genericDiffusiveL2Error_scale {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (F G:NNReal→Ω→ℝ) (h0:∀ᵐω∂μ,F 0 ω=G 0 ω)
    (hFG:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(F T ω-G T ω)^2∂μ)) atTop (𝓝 0)) (s:NNReal):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,(F (T*s) ω-G (T*s) ω)^2∂μ)) atTop (𝓝 0):=by
  by_cases hs:s=0
  · subst s
    have H:(∫ω,(F 0 ω-G 0 ω)^2∂μ)=0:=by rw [←integral_zero];apply integral_congr_ae;filter_upwards [h0] with ω h;simp [h]
    simp only [mul_zero,H]
    exact tendsto_const_nhds
  · have hS:Tendsto (fun T:NNReal=>T*s) atTop atTop:=Tendsto.atTop_mul_const (pos_iff_ne_zero.mpr hs) tendsto_id
    have H:=(hFG.comp hS).const_mul (s:ℝ)
    simp only [mul_zero,Function.comp_apply] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:NNReal)] with T hT
    push_cast
    field_simp [(show (T:ℝ)≠0 by exact_mod_cast hT.ne'),(show (s:ℝ)≠0 by exact_mod_cast hs)]
theorem initialRayClock_randomTimeScale (a:ℝ) (s:NNReal):
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(initialRayClock a (T*s):ℝ)) atTop (𝓝 (|a| *(s:ℝ))):=by
  have hInv:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hErr:Tendsto (fun T:NNReal=>|(T:ℝ)⁻¹*(initialRayClock a (T*s):ℝ)- |a| *(s:ℝ)|) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hInv
    · exact Eventually.of_forall fun _=>abs_nonneg _
    · filter_upwards [eventually_gt_atTop (0:NNReal)] with T hT
      have hT0:(0:ℝ)<T:=by exact_mod_cast hT
      have H:=initialRayClock_error a (T*s)
      have hEq:(T:ℝ)⁻¹*(initialRayClock a (T*s):ℝ)- |a| *(s:ℝ)=(T:ℝ)⁻¹*((initialRayClock a (T*s):ℝ)- |a| *((T*s:NNReal):ℝ)):=by push_cast;field_simp[hT0.ne']
      rw [hEq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hT0.le)]
      simpa using mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hT0.le)
  exact (tendsto_iff_dist_tendsto_zero).mpr (by simpa [Real.dist_eq] using hErr)
#print axioms genericDiffusiveL2Error_add
#print axioms genericDiffusiveL2Error_scale
#print axioms initialRayClock_randomTimeScale
end
end ASEP1D
