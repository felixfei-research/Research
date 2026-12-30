import ASEPGenericMartingaleCharacteristicTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericComplexBoundedPastMultiplierZero {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (g:Ω→ℝ) (hg:Integrable g μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a ∂μ=0)
    (f:Ω→ℂ) (hf:@StronglyMeasurable Ω ℂ _ m₀ f) (C:ℝ) (hC:0≤C) (hB:∀ᵐa∂μ,‖f a‖≤C):
    (∫a,f a*(g a:ℂ) ∂μ)=0:=by
  letI:MeasurableSpace Ω:=m
  have hfr:@StronglyMeasurable Ω ℝ _ m₀ (fun a=>(f a).re):=Complex.continuous_re.comp_stronglyMeasurable hf
  have hfi:@StronglyMeasurable Ω ℝ _ m₀ (fun a=>(f a).im):=Complex.continuous_im.comp_stronglyMeasurable hf
  have HR:=actualPalmBoundedPastMultiplierZero hm μ g hg h0 _ hfr C hC
    (hB.mono (fun a ha=>(Complex.abs_re_le_norm (f a)).trans ha))
  have HI:=actualPalmBoundedPastMultiplierZero hm μ g hg h0 _ hfi C hC
    (hB.mono (fun a ha=>(Complex.abs_im_le_norm (f a)).trans ha))
  have hgC:Integrable (fun a=>(g a:ℂ)) μ:=Complex.ofRealLI.toContinuousLinearMap.integrable_comp hg
  have hI:Integrable (fun a=>f a*(g a:ℂ)) μ:=by
    apply (hg.norm.const_mul C).mono'
    · exact ((hf.measurable.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable.mul hgC.aestronglyMeasurable)
    · filter_upwards [hB] with a ha
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  apply Complex.ext
  · change Complex.reCLM (∫a,f a*(g a:ℂ) ∂μ)=0
    rw [←Complex.reCLM.integral_comp_comm hI]
    simpa [Complex.mul_re] using HR
  · change Complex.imCLM (∫a,f a*(g a:ℂ) ∂μ)=0
    rw [←Complex.imCLM.integral_comp_comm hI]
    simpa [Complex.mul_im] using HI

#print axioms asepGenericComplexBoundedPastMultiplierZero
end
end ASEPTwoPin
