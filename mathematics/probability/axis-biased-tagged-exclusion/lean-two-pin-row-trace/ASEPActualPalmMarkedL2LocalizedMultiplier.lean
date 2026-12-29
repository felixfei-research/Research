import ASEPActualPalmMarkedMixedCompensatorLocalized
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmIntegrablePastMultiplierLocalizedZero {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (g:Ω→ℝ) (hg:Integrable g μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a ∂μ=0)
    (f:Ω→ℝ) (hf:@StronglyMeasurable Ω ℝ _ m₀ f) (hfg:Integrable (fun a=>f a*g a) μ)
    (B:Set Ω) (hB:@MeasurableSet Ω m₀ B):
    (∫a in B,f a*g a ∂μ)=0:=by
  apply actualPalmIntegrablePastMultiplierZero hm (μ.restrict B) g hg.integrableOn _ f hf hfg.integrableOn
  intro A hA
  rw [Measure.restrict_restrict (hm A hA)]
  exact h0 (A∩B) (@MeasurableSet.inter _ m₀ A B hA hB)

theorem actualPalmLocalizedMartingaleProductIncrement {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (M N M' N':Ω→ℝ)
    (hM:MemLp M 2 μ) (hN:MemLp N 2 μ) (hM':MemLp M' 2 μ) (hN':MemLp N' 2 μ)
    (hMad:@StronglyMeasurable Ω ℝ _ m₀ M) (hNad:@StronglyMeasurable Ω ℝ _ m₀ N)
    (hMI:Integrable (fun a=>M' a-M a) μ) (hNI:Integrable (fun a=>N' a-N a) μ)
    (hM0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,M' a-M a ∂μ=0)
    (hN0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,N' a-N a ∂μ=0)
    (B:Set Ω) (hB:@MeasurableSet Ω m₀ B):
    (∫a in B,M' a*N' a ∂μ)-(∫a in B,M a*N a ∂μ)=∫a in B,(M' a-M a)*(N' a-N a) ∂μ:=by
  have h1:Integrable (fun a=>M a*(N' a-N a)) μ:=hM.integrable_mul (hN'.sub hN)
  have h2:Integrable (fun a=>N a*(M' a-M a)) μ:=hN.integrable_mul (hM'.sub hM)
  have h3:Integrable (fun a=>(M' a-M a)*(N' a-N a)) μ:=(hM'.sub hM).integrable_mul (hN'.sub hN)
  have H1:=actualPalmIntegrablePastMultiplierLocalizedZero hm μ _ hNI hN0 M hMad h1 B hB
  have H2:=actualPalmIntegrablePastMultiplierLocalizedZero hm μ _ hMI hM0 N hNad h2 B hB
  have hMN:Integrable (fun a=>M a*N a) (μ.restrict B):=(hM.integrable_mul hN).integrableOn
  have hMN':Integrable (fun a=>M' a*N' a) (μ.restrict B):=(hM'.integrable_mul hN').integrableOn
  rw [←integral_sub hMN' hMN]
  calc
    _=∫a in B,M a*(N' a-N a)+N a*(M' a-M a)+(M' a-M a)*(N' a-N a) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by ring)
    _=_:=by
      have hsum:Integrable (fun a=>M a*(N' a-N a)+N a*(M' a-M a)) (μ.restrict B):=(h1.add h2).integrableOn
      rw [integral_add hsum h3.integrableOn,integral_add h1.integrableOn h2.integrableOn,H1,H2,zero_add,zero_add]

#print axioms actualPalmIntegrablePastMultiplierLocalizedZero
#print axioms actualPalmLocalizedMartingaleProductIncrement
end
end ASEPTwoPin
