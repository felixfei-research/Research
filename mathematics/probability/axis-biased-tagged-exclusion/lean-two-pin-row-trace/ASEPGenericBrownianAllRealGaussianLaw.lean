import ASEPFiniteRangePhysicalPaperFCLT
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepBrownianAllRealDisjointGaussianLaw {I:Type*}[Fintype I](A B C:ℝ)(s t:I→ASEPBrownianInterval)
    (hst:∀i,s i≤t i)(hdisj:∀i j,i≠j→t i≤s j∨t j≤s i):
    Measure.map (asepBrownianDisjointBlockIncrement s t) (asepBrownianVectorBorelLaw A B C)=
      asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianBlockWidth s t)):=by
  let μ:ProbabilityMeasure (I×Fin 2→ℝ):=⟨Measure.map (asepBrownianDisjointBlockIncrement s t) (asepBrownianVectorBorelLaw A B C),Measure.isProbabilityMeasure_map (asepBrownianDisjointBlockIncrementContinuous s t).measurable.aemeasurable⟩
  change (μ:Measure (I×Fin 2→ℝ))=_
  let ν:ProbabilityMeasure (I×Fin 2→ℝ):=⟨asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (asepBrownianBlockWidth s t)),inferInstance⟩
  change (μ:Measure (I×Fin 2→ℝ))=(ν:Measure (I×Fin 2→ℝ))
  have H:Tendsto (fun _:ℕ=>μ) atTop (𝓝 ν):=by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    intro f
    let g:C(I×Fin 2→ℝ,ℂ):=⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
    have hg(x:I×Fin 2→ℝ):‖g x‖≤‖f‖:=by
      change ‖(f x:ℂ)‖≤‖f‖
      rw [Complex.norm_real]
      exact BoundedContinuousFunction.norm_coe_le_norm f x
    have H:=asepBrownianAllRealDisjointBlockWeak A B C s t hst hdisj g ‖f‖ (norm_nonneg _) hg
    have hmap:(∫x,g x ∂(μ:Measure (I×Fin 2→ℝ)))=∫x,g (asepBrownianDisjointBlockIncrement s t x) ∂asepBrownianVectorBorelLaw A B C:=
      integral_map (asepBrownianDisjointBlockIncrementContinuous s t).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable
    rw [←hmap] at H
    change (∫x,(f x:ℂ) ∂(μ:Measure (I×Fin 2→ℝ)))=(∫x,(f x:ℂ) ∂(ν:Measure (I×Fin 2→ℝ))) at H
    rw [integral_complex_ofReal,integral_complex_ofReal] at H
    rw [show (∫x,f x ∂(μ:Measure (I×Fin 2→ℝ)))=(∫x,f x ∂(ν:Measure (I×Fin 2→ℝ))) by exact_mod_cast H]
    exact tendsto_const_nhds
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds H)
#print axioms asepBrownianAllRealDisjointGaussianLaw
end
end ASEPTwoPin
