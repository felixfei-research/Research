import ASEP1DLabParticleMovingSqBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem bounded_movingIntegral_envelope (T:NNReal) (f:ℝ→ℝ) (hf:Measurable f) (C:ℝ) (hC:∀v,|f v|≤C)
    (t:NNReal) (ht:t≤T):
    (∫v in (0:ℝ)..(t:ℝ),f v)^2≤(T:ℝ)*(∫v in (0:ℝ)..(T:ℝ),f v^2):=by
  let ν:=volume.restrict (Ioc (0:ℝ) (t:ℝ))
  let μ:=volume.restrict (Ioc (0:ℝ) (T:ℝ))
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hM:MemLp f 2 ν:=MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hC _)
  have hν:ν.real Set.univ=(t:ℝ):=by unfold ν Measure.real;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (by simp),sub_zero]
  have H:=integral_square_mass_bound ν f hM
  rw [hν] at H
  have hI:Integrable (fun v=>f v^2) μ:=by
    apply Integrable.of_bound (hf.pow_const 2).stronglyMeasurable.aestronglyMeasurable (C^2)
    exact Eventually.of_forall fun v=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [hC v,abs_nonneg (f v),sq_abs (f v)]
  have hle:ν≤μ:=Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)) le_rfl
  have Hle:(∫v,f v^2∂ν)≤∫v,f v^2∂μ:=integral_mono_measure hle (Eventually.of_forall fun v=>sq_nonneg _) hI
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(t:ℝ) by exact NNReal.coe_nonneg t),intervalIntegral.integral_of_le (show (0:ℝ)≤(T:ℝ) by exact NNReal.coe_nonneg T)]
  exact H.trans (mul_le_mul (NNReal.coe_le_coe.mpr ht) Hle (integral_nonneg fun _=>sq_nonneg _) (NNReal.coe_nonneg T))
#print axioms bounded_movingIntegral_envelope
end
end ASEP1D
