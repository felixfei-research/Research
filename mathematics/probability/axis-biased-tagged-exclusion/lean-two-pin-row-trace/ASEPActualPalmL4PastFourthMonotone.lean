import ASEPActualPalmMarkedCylinderFourthMoment
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmFourthConvexTangent (x y:ℝ):x^4≤y^4-4*x^3*(y-x):=by
  have H:0≤(y-x)^2*((y+x)^2+2*x^2):=by positivity
  nlinarith only [H]

theorem actualPalmBoundedFourthPastMonotone {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ]
    (f g:Ω→ℝ) (hF:@StronglyMeasurable Ω ℝ _ m₀ f) (hG:@StronglyMeasurable Ω ℝ _ m g)
    (C:ℝ) (hC:0≤C) (hBound:∀ᵐa ∂μ,|f a|≤C∧|g a|≤C)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a-f a ∂μ=0)
    (B:Set Ω) (hB:@MeasurableSet Ω m₀ B):
    (∫a in B,(f a)^4 ∂μ)≤∫a in B,(g a)^4 ∂μ:=by
  letI:MeasurableSpace Ω:=m
  have hB':MeasurableSet B:=hm B hB
  have hFm:StronglyMeasurable f:=hF.mono hm
  have hD:Integrable (fun a=>g a-f a) μ:=by
    apply Integrable.of_bound (hG.sub hFm).aestronglyMeasurable (2*C)
    filter_upwards [hBound] with a h
    change ‖g a-f a‖≤_
    rw [Real.norm_eq_abs]
    have H:=abs_sub_le (g a) 0 (f a)
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith [h.1,h.2]
  have hPow (x:Ω→ℝ) (hx:StronglyMeasurable x) (hb:∀ᵐa ∂μ,|x a|≤C):Integrable (fun a=>x a^4) μ:=by
    apply Integrable.of_bound (hx.pow 4).aestronglyMeasurable (C^4)
    filter_upwards [hb] with a ha
    simp only [Real.norm_eq_abs,Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  have hF4:=hPow f hFm (hBound.mono fun _ h=>h.1)
  have hG4:=hPow g hG (hBound.mono fun _ h=>h.2)
  have hP:Integrable (fun a=>f a^3*(g a-f a)) μ:=by
    apply Integrable.of_bound ((hFm.pow 3).mul (hG.sub hFm)).aestronglyMeasurable (C^3*(2*C))
    filter_upwards [hBound] with a h
    simp only [Real.norm_eq_abs,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,abs_mul,abs_pow]
    apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h.1 _) _ (abs_nonneg _) (by positivity)
    have H:=abs_sub_le (g a) 0 (f a)
    simp only [sub_zero,zero_sub,abs_neg] at H
    linarith [h.1,h.2]
  have hZero:=actualPalmIntegrablePastMultiplierLocalizedZero hm μ (fun a=>g a-f a) hD h0
    (fun a=>f a^3) (hF.pow 3) hP B hB
  have H: (∫a in B,f a^4 ∂μ)≤∫a in B,g a^4-4*(f a^3*(g a-f a)) ∂μ:=by
    apply setIntegral_mono_on hF4.integrableOn (hG4.sub (hP.const_mul 4)).integrableOn hB'
    intro a _
    change f a^4≤g a^4-4*(f a^3*(g a-f a))
    nlinarith [actualPalmFourthConvexTangent (f a) (g a)]
  rw [integral_sub hG4.integrableOn (hP.const_mul 4).integrableOn,integral_const_mul,hZero,mul_zero,sub_zero] at H
  exact H

#print axioms actualPalmFourthConvexTangent
#print axioms actualPalmBoundedFourthPastMonotone
end
end ASEPTwoPin
