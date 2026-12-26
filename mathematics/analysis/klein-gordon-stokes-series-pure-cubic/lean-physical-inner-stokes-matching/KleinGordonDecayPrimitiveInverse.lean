import KleinGordonPhysicalAxisBorelSolution

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
set_option maxHeartbeats 1400000

/-- A decaying function is recovered from its true integrable derivative at
infinity. The inverse-power bound retains the exact exponent and constant. -/
theorem decaying_primitive_power_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F f : ℝ→E) (x a K : ℝ) (hx : 0<x) (ha : a< -1) (hK : 0≤K)
    (hf : ContinuousOn f (Ici x))
    (hd : ∀ t∈Ici x,HasDerivAt F (f t) t)
    (hT : Tendsto F atTop (nhds 0))
    (hbound : ∀ t∈Ici x,‖f t‖≤K*t^a) :
    ‖F x‖≤K*(-x^(a+1)/(a+1)) := by
  have hiK := (integrableOn_Ioi_rpow_of_lt ha hx).const_mul K
  have hi : IntegrableOn f (Ioi x) := by
    apply hiK.mono' ((hf.mono (fun t ht=>show t∈Ici x from (show x<t from ht).le)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=x))] with t ht
    exact hbound t (show t∈Ici x from (show x<t from ht).le)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hT
  rw [zero_sub] at he
  have hn : ‖F x‖=‖∫ t in Ioi x,f t‖ := by rw [he,norm_neg]
  rw [hn]
  calc
    _ ≤ ∫ t in Ioi x,‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi x,K*t^a := integral_mono_ae hi.norm hiK (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=x))] with t ht
      exact hbound t (show t∈Ici x from (show x<t from ht).le))
    _ = _ := by rw [integral_const_mul,integral_Ioi_rpow_of_lt ha hx]

/-- Vanishing of an E-valued function with an actual inverse-power bound
on a real half-ray. -/
theorem tendsto_zero_of_inverse_power_bound {E : Type*} [NormedAddCommGroup E]
    (f : ℝ→E) (R K b : ℝ) (hb : b<0) (h : ∀ t>R,‖f t‖≤K*t^b) :
    Tendsto f atTop (nhds 0) := by
  have hT : Tendsto (fun t:ℝ=>K*t^b) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0< -b)).const_mul K
  apply tendsto_zero_iff_norm_tendsto_zero.2
  exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) (by
    filter_upwards [eventually_gt_atTop R] with t ht
    exact h t ht) hT

end KGActual
#print axioms KGActual.decaying_primitive_power_bound
#print axioms KGActual.tendsto_zero_of_inverse_power_bound
