import ASEP1DLineCylinderHistoryChange
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem genericHistoryIntegralError {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (B:Set Ω) (f:Ω→ℝ→ℝ) (hf:Measurable (Function.uncurry f)) (K C d:ℝ) (hd:0≤d) (hC:0≤C)
    (hK:∀a v,|f a v|≤K)
    (hChange:∀v∈Ioc (0:ℝ) d,|(∫a in B,f a v∂μ)-(∫a in B,f a 0∂μ)|≤C*v):
    |(∫a in B,(∫v in 0..d,f a v)∂μ)-(∫a in B,d*f a 0∂μ)|≤C*d^2:=by
  let ν:=volume.restrict (Ioc (0:ℝ) d)
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have hF:Integrable (Function.uncurry f) ((μ.restrict B).prod ν):=Integrable.of_bound hf.stronglyMeasurable.aestronglyMeasurable K
    (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs];exact hK _ _)
  simp_rw [intervalIntegral.integral_of_le hd]
  change |(∫a in B,(∫v,f a v ∂ν) ∂μ)-∫a in B,d*f a 0∂μ|≤_
  rw [integral_integral_swap hF,integral_const_mul]
  have hA:Integrable (fun v=>∫a in B,f a v ∂μ) ν:=hF.integral_prod_right
  let g:=∫a in B,f a 0∂μ
  have hG:(∫v,g ∂ν)=d*g:=by
    rw [integral_const,smul_eq_mul]
    change (volume.restrict (Ioc (0:ℝ) d)).real Set.univ*g=_
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hd]
  change |(∫v,∫a in B,f a v ∂μ ∂ν)-d*g|≤_
  rw [←hG,←integral_sub hA (integrable_const g),←Real.norm_eq_abs]
  have H:=norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun v=>(∫a in B,f a v ∂μ)-g)
    (C:=C*d)
    (by
      have hν:∀ᵐv∂ν,v∈Ioc (0:ℝ) d:=ae_restrict_mem measurableSet_Ioc
      filter_upwards [hν] with v hv
      rw [Real.norm_eq_abs]
      exact (hChange v hv).trans (mul_le_mul_of_nonneg_left hv.2 hC))
  have hν:ν.real Set.univ=d:=by unfold ν Measure.real;rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hd]
  rw [hν] at H
  apply H.trans_eq
  ring
#print axioms genericHistoryIntegralError
end
end ASEP1D
