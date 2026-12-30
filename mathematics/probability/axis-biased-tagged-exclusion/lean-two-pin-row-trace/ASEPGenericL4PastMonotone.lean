import ASEPGenericL4Products
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepGenericFourthPastMonotone {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ]
    (f g:Ω→ℝ) (hF:@StronglyMeasurable Ω ℝ _ m₀ f) (hG:@StronglyMeasurable Ω ℝ _ m g)
    (hf:MemLp f 4 μ) (hg:MemLp g 4 μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a-f a ∂μ=0)
    (B:Set Ω) (hB:@MeasurableSet Ω m₀ B):
    (∫a in B,(f a)^4 ∂μ)≤∫a in B,(g a)^4 ∂μ:=by
  letI:MeasurableSpace Ω:=m
  have hB':MeasurableSet B:=hm B hB
  have hFm:StronglyMeasurable f:=hF.mono hm
  have hD:Integrable (fun a=>g a-f a) μ:=(hg.sub hf).integrable (by norm_num)
  have hF4:=asepGenericL4Fourth f hf
  have hG4:=asepGenericL4Fourth g hg
  have hP:=asepGenericL4FourthProduct f (fun a=>g a-f a) hf (hg.sub hf)
  have hZero:=actualPalmIntegrablePastMultiplierLocalizedZero hm μ (fun a=>g a-f a) hD h0
    (fun a=>f a^3) (hF.pow 3) hP B hB
  have H: (∫a in B,f a^4 ∂μ)≤∫a in B,g a^4-4*(f a^3*(g a-f a)) ∂μ:=by
    apply setIntegral_mono_on hF4.integrableOn (hG4.sub (hP.const_mul 4)).integrableOn hB'
    intro a _
    change f a^4≤g a^4-4*(f a^3*(g a-f a))
    nlinarith [actualPalmFourthConvexTangent (f a) (g a)]
  rw [integral_sub hG4.integrableOn (hP.const_mul 4).integrableOn,integral_const_mul,hZero,mul_zero,sub_zero] at H
  exact H

#print axioms asepGenericFourthPastMonotone
end
end ASEPTwoPin
