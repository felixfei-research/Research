import ASEPActualPalmMarkedStationaryCovarianceCesaro
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmBoundedProcessVarianceFubini {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (ν:Measure ℝ) [IsFiniteMeasure ν] (f:Ω→ℝ→ℝ) (hf:Measurable (Function.uncurry f))
    (C:ℝ) (hC:0≤C) (hB:∀a t,|f a t|≤C):
    (∫a,(∫s,f a s ∂ν)^2 ∂μ)=∫s,∫t,∫a,f a s*f a t ∂μ ∂ν ∂ν:=by
  let g:=fun a:Ω=>fun z:ℝ×ℝ=>f a z.1*f a z.2
  have hG:Measurable (Function.uncurry g):=by
    have h1:Measurable (fun z:Ω×(ℝ×ℝ)=>(z.1,z.2.1)):=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h2:Measurable (fun z:Ω×(ℝ×ℝ)=>(z.1,z.2.2)):=measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact (hf.comp h1).mul (hf.comp h2)
  have hGi:Integrable (Function.uncurry g) (μ.prod (ν.prod ν)):=Integrable.of_bound hG.stronglyMeasurable.aestronglyMeasurable (C*C)
    (Eventually.of_forall fun z=>by
      change ‖f z.1 z.2.1*f z.1 z.2.2‖≤_
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hC)
  have hg:∀a,Integrable (g a) (ν.prod ν):=fun a=>Integrable.of_bound
    (hG.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable (C*C)
      (Eventually.of_forall fun z=>by unfold g;rw [Real.norm_eq_abs,abs_mul];exact mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hC)
  have he:∀a,(∫s,f a s ∂ν)^2=∫z,g a z ∂ν.prod ν:=by
    intro a
    rw [integral_prod (g a) (hg a)]
    unfold g
    simp_rw [integral_const_mul]
    rw [integral_mul_const,pow_two]
  calc
    _=∫a,∫z,g a z ∂ν.prod ν ∂μ:=integral_congr_ae (Eventually.of_forall he)
    _=∫z,∫a,g a z ∂μ ∂ν.prod ν:=integral_integral_swap hGi
    _=_:=integral_prod (fun z=>∫a,g a z ∂μ) hGi.integral_prod_right

#print axioms actualPalmBoundedProcessVarianceFubini
end
end ASEPTwoPin
