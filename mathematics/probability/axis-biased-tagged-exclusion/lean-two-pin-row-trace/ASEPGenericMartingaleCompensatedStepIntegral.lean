import ASEPGenericMartingaleCompensatedTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericBoundedComplexMultiplierIntegrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f g:Ω→ℂ) (hf:AEStronglyMeasurable f μ) (hg:Integrable g μ) (C:ℝ) (hC:∀ᵐa∂μ,‖f a‖≤C):
    Integrable (fun a=>f a*g a) μ:=by
  apply (hg.norm.const_mul C).mono' (hf.mul hg.aestronglyMeasurable)
  exact hC.mono fun a ha=>by change ‖f a*g a‖≤_;rw [norm_mul];exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem asepGenericCompensatedStepIntegralBound {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ]
    (x d:Ω→ℝ) (hx:Integrable x μ) (hd:Integrable d μ) (hx2:Integrable (fun a=>(x a)^2) μ)
    (herr:Integrable (fun a=>4*|x a|^3+4*d a*|x a|+(d a)^2) μ)
    (hd0:∀ᵐa∂μ,0≤d a∧d a≤1)
    (hMean:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,x a ∂μ=0)
    (hVar:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,d a-(x a)^2/2 ∂μ=0)
    (f:Ω→ℂ) (hf:@StronglyMeasurable Ω ℂ _ m₀ f) (C:ℝ) (hC:0≤C) (hB:∀ᵐa∂μ,‖f a‖≤C):
    ‖∫a,f a*asepCompensatedCharacteristicStep (x a) (d a) ∂μ‖≤
      C*(∫a,4*|x a|^3+4*d a*|x a|+(d a)^2 ∂μ):=by
  letI:MeasurableSpace Ω:=m
  let P:Ω→ℂ:=fun a=>(x a:ℂ)*Complex.I+(d a:ℂ)-(x a:ℂ)^2/2
  let Z:Ω→ℂ:=fun a=>asepCompensatedCharacteristicStep (x a) (d a)
  let R:Ω→ℝ:=fun a=>4*|x a|^3+4*d a*|x a|+(d a)^2
  have hfa:AEStronglyMeasurable f μ:=(hf.mono hm).aestronglyMeasurable
  have hxC:Integrable (fun a=>(x a:ℂ)) μ:=Complex.ofRealCLM.integrable_comp hx
  have hvI:Integrable (fun a=>d a-(x a)^2/2) μ:=hd.sub (by simpa [div_eq_mul_inv,mul_comm] using hx2.const_mul (1/2:ℝ))
  have hvC:Integrable (fun a=>((d a-(x a)^2/2:ℝ):ℂ)) μ:=Complex.ofRealCLM.integrable_comp hvI
  have hX:=asepGenericComplexBoundedPastMultiplierZero hm μ x hx hMean f hf C hC hB
  have hV:=asepGenericComplexBoundedPastMultiplierZero hm μ (fun a=>d a-(x a)^2/2) hvI hVar f hf C hC hB
  have hFX:=asepGenericBoundedComplexMultiplierIntegrable μ f _ hfa hxC C hB
  have hFV:=asepGenericBoundedComplexMultiplierIntegrable μ f _ hfa hvC C hB
  have hPoly(a:Ω):f a*P a=(f a*(x a:ℂ))*Complex.I+f a*((d a-(x a)^2/2:ℝ):ℂ):=by unfold P;push_cast;ring
  have hPI:Integrable (fun a=>f a*P a) μ:=by simp_rw [hPoly];exact (hFX.mul_const _).add hFV
  have hP:(∫a,f a*P a ∂μ)=0:=by
    simp_rw [hPoly]
    rw [integral_add (hFX.mul_const _) hFV,integral_mul_const,hX,hV,zero_mul,add_zero]
  have hZ:AEStronglyMeasurable Z μ:=by
    unfold Z asepCompensatedCharacteristicStep asepCharacteristicPhase
    exact ((Complex.continuous_exp.comp_aestronglyMeasurable (hxC.aestronglyMeasurable.mul_const _)).mul
      (Complex.continuous_exp.comp_aestronglyMeasurable (Complex.ofRealCLM.integrable_comp hd).aestronglyMeasurable)).sub aestronglyMeasurable_const
  have hPexpr:P=(fun a=>(x a:ℂ)*Complex.I+((d a-(x a)^2/2:ℝ):ℂ)):=by funext a;unfold P;push_cast;ring
  have hPA:AEStronglyMeasurable P μ:=by rw [hPexpr];exact ((hxC.mul_const Complex.I).add hvC).aestronglyMeasurable
  have hRI:Integrable (fun a=>f a*(Z a-P a)) μ:=by
    apply (herr.const_mul C).mono'
    · exact hfa.mul (hZ.sub hPA)
    · filter_upwards [hB,hd0] with a ha hda
      rw [norm_mul]
      exact mul_le_mul ha (asepCompensatedCharacteristicTaylor (x a) (d a) hda.1 hda.2) (norm_nonneg _)
        (le_trans (norm_nonneg _) ha)
  have he:(fun a=>f a*Z a)=(fun a=>f a*(Z a-P a)+f a*P a):=by funext a;ring
  change ‖∫a,f a*Z a ∂μ‖≤_
  rw [he,integral_add hRI hPI,hP,add_zero]
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_const_mul]
  apply integral_mono_ae hRI.norm (herr.const_mul C)
  filter_upwards [hB,hd0] with a ha hda
  rw [norm_mul]
  exact mul_le_mul ha (asepCompensatedCharacteristicTaylor (x a) (d a) hda.1 hda.2) (norm_nonneg _) hC

#print axioms asepGenericBoundedComplexMultiplierIntegrable
#print axioms asepGenericCompensatedStepIntegralBound
end
end ASEPTwoPin
