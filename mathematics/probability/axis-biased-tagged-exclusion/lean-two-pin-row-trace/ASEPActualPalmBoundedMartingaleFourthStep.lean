import ASEPActualPalmTaggedCorrectorEndpointNegligible
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmFourthIncrementPolynomial (x y K:ℝ) (hK:0≤K) (hy:|y|≤K):
    (x+y)^4≤x^4+4*x^3*y+8*x^2*y^2+3*K^2*y^2:=by
  have hy2:y^2≤K^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr hy
  have h1:0≤2*(x-y)^2*y^2:=by positivity
  have h2:0≤3*(K^2-y^2)*y^2:=mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hy2)) (sq_nonneg _)
  nlinarith only [h1,h2]

theorem actualPalmBoundedFourthStep {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (X Y:Ω→ℝ) (hX:Integrable (fun a=>X a^4) μ) (hXY:Integrable (fun a=>X a^3*Y a) μ)
    (hX2Y2:Integrable (fun a=>X a^2*Y a^2) μ) (hY2:Integrable (fun a=>Y a^2) μ)
    (hS:Integrable (fun a=>(X a+Y a)^4) μ)
    (K C:ℝ) (hK:0≤K) (hC:0≤C) (hY:∀ᵐa ∂μ,|Y a|≤K)
    (hZero:(∫a,X a^3*Y a ∂μ)=0)
    (hSq:(∫a,X a^2*Y a^2 ∂μ)≤C*(∫a,X a^2 ∂μ)) (hV:(∫a,Y a^2 ∂μ)≤C):
    (∫a,(X a+Y a)^4 ∂μ)≤(∫a,X a^4 ∂μ)+8*C*(∫a,X a^2 ∂μ)+3*K^2*C:=by
  have hI:=((hX.add (hXY.const_mul 4)).add (hX2Y2.const_mul 8)).add (hY2.const_mul (3*K^2))
  have h:=integral_mono_ae hS hI (by
    filter_upwards [hY] with a ha
    dsimp only [Pi.add_apply]
    nlinarith [actualPalmFourthIncrementPolynomial (X a) (Y a) K hK ha])
  change (∫a,(X a+Y a)^4 ∂μ)≤∫a,(X a^4+4*(X a^3*Y a)+8*(X a^2*Y a^2))+3*K^2*Y a^2 ∂μ at h
  have hI1:Integrable (fun a=>X a^4+4*(X a^3*Y a)) μ:=hX.add (hXY.const_mul 4)
  have hI2:Integrable (fun a=>X a^4+4*(X a^3*Y a)+8*(X a^2*Y a^2)) μ:=hI1.add (hX2Y2.const_mul 8)
  rw [integral_add hI2 (hY2.const_mul (3*K^2)),
    integral_add hI1 (hX2Y2.const_mul 8),integral_add hX (hXY.const_mul 4),
    integral_const_mul,integral_const_mul,integral_const_mul,hZero,mul_zero,add_zero] at h
  apply h.trans
  nlinarith [mul_le_mul_of_nonneg_left hSq (by norm_num:0≤(8:ℝ)),mul_le_mul_of_nonneg_left hV (by positivity:0≤3*K^2)]

#print axioms actualPalmFourthIncrementPolynomial
#print axioms actualPalmBoundedFourthStep
end
end ASEPTwoPin
