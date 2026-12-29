import ASEPActualPalmMarkedRawAxisArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmL2PastSquareMonotone {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) [IsFiniteMeasure μ]
    (f g:Ω→ℝ) (hf:MemLp f 2 μ) (hg:MemLp g 2 μ)
    (hM:@StronglyMeasurable Ω ℝ _ m₀ f)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a-f a ∂μ=0)
    (B:Set Ω) (hB:@MeasurableSet Ω m₀ B):
    (∫a in B,(f a)^2 ∂μ)≤∫a in B,(g a)^2 ∂μ:=by
  letI:MeasurableSpace Ω:=m
  have hB':MeasurableSet B:=hm B hB
  have hD:MemLp (fun a=>g a-f a) 2 μ:=hg.sub hf
  have hI:Integrable (fun a=>g a-f a) μ:=hD.integrable (by norm_num)
  let F:=B.indicator f
  have hFm:@StronglyMeasurable Ω ℝ _ m₀ F:=by
    letI:MeasurableSpace Ω:=m₀
    exact hM.indicator hB
  have hFI:MemLp F 2 μ:=hf.indicator hB'
  have hK:=actualPalmIntegrablePastMultiplierZero hm μ (fun a=>g a-f a) hI h0 F hFm (hFI.integrable_mul hD)
  have hK':(∫a in B,f a*(g a-f a) ∂μ)=0:=by
    rw [←integral_indicator hB']
    apply Eq.trans _ hK
    apply integral_congr_ae
    exact Eventually.of_forall fun a=>by by_cases ha:a∈B <;> simp [F,ha]
  have hF2:Integrable (fun a=>(f a)^2) μ:=(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hD2:Integrable (fun a=>(g a-f a)^2) μ:=(memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have hFD:Integrable (fun a=>f a*(g a-f a)) μ:=hf.integrable_mul hD
  have hE:(∫a in B,(g a)^2 ∂μ)=(∫a in B,(f a)^2 ∂μ)+2*(∫a in B,f a*(g a-f a) ∂μ)+(∫a in B,(g a-f a)^2 ∂μ):=by
    calc
      _=∫a in B,(f a)^2+2*(f a*(g a-f a))+(g a-f a)^2 ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by ring)
      _=_:=by
        have hIP:Integrable (fun a=>f a^2+2*(f a*(g a-f a))) μ:=hF2.add (hFD.const_mul 2)
        rw [integral_add hIP.integrableOn hD2.integrableOn,
          integral_add hF2.integrableOn (hFD.const_mul 2).integrableOn,integral_const_mul]
  rw [hE,hK',mul_zero,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _=>sq_nonneg _)

#print axioms actualPalmL2PastSquareMonotone
end
end ASEPTwoPin
