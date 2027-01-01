import RobinInteriorStripCutoff
import RobinFiberEndpointMean
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff Interval
namespace RobinFull
set_option maxHeartbeats 1600000
theorem strip_cutoff_integral_limit {F:ℝ→ℝ} (hF:IntegrableOn F (Ioo (0:ℝ) 1) volume):
    Tendsto (fun n=>∫ t,stripCutoff n t*F t) atTop (𝓝 (∫ t in Ioo (0:ℝ) 1,F t)) := by
  have hEq (n:ℕ):(∫ t,stripCutoff n t*F t)=∫ t in Ioo (0:ℝ) 1,stripCutoff n t*F t:=by
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun t=>by
      by_cases ht:t∈Ioo (0:ℝ) 1
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        change stripCutoff n t*F t=0
        rw [show stripCutoff n t=0 from Function.notMem_support.mp (fun h=>ht ((strip_cutoff_properties n).2.2.1 (subset_tsupport _ h))),zero_mul]
  simp_rw [hEq]
  apply tendsto_integral_of_dominated_convergence (fun t=>|F t|)
  · exact fun n=>(strip_cutoff_properties n).1.continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · exact hF.abs
  · intro n
    exact ae_of_all _ fun t=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ((strip_cutoff_properties n).2.2.2 t).1]
      exact mul_le_of_le_one_left (abs_nonneg _) ((strip_cutoff_properties n).2.2.2 t).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [strip_cutoff_eventually_one ht] with n hn
    rw [hn,one_mul]
theorem strip_smooth_ibp {η ψ:ℝ→ℝ} (hη:ContDiff ℝ 1 η) (hψ:ContDiff ℝ 1 ψ)
    (hS:tsupport η⊆Ioo (0:ℝ) 1) :
    -(∫ y,deriv η y*((Ioo (0:ℝ) 1).indicator ψ y))=∫ y,η y*((Ioo (0:ℝ) 1).indicator (deriv ψ) y) := by
  have h0:η 0=0:=Function.notMem_support.mp (fun h=>by have H:=hS (subset_tsupport _ h);norm_num at H)
  have h1:η 1=0:=Function.notMem_support.mp (fun h=>by have H:=hS (subset_tsupport _ h);norm_num at H)
  have hDc:=hη.continuous_deriv (by norm_num)
  have hPc:=hψ.continuous_deriv (by norm_num)
  have H:=intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt hη.continuous.continuousOn hψ.continuous.continuousOn
    (fun y _=>(hη.differentiable (by norm_num) y).hasDerivAt)
    (fun y _=>(hψ.differentiable (by norm_num) y).hasDerivAt)
    (hDc.intervalIntegrable (μ:=volume) 0 1) (hPc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add ((hDc.mul hψ.continuous).intervalIntegrable _ _) ((hη.continuous.mul hPc).intervalIntegrable _ _),
    h0,h1,zero_mul,zero_mul,sub_self,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at H
  have he (f g:ℝ→ℝ):(∫ y,f y*((Ioo (0:ℝ) 1).indicator g y))=∫ y in Ioo (0:ℝ) 1,f y*g y:=by
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by by_cases hy:y∈Ioo (0:ℝ) 1 <;> simp [hy]
  rw [he,he]
  linarith
#print axioms strip_cutoff_integral_limit
#print axioms strip_smooth_ibp
end RobinFull
