import ASEP1DGenericBoundedCondExp
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem clippedConditional_orthogonal {Ω:Type*} [m0:MeasurableSpace Ω] (m:MeasurableSpace Ω) (hm:m≤m0)
    (μ:@Measure Ω m0) [IsFiniteMeasure μ] (B:Set Ω) (hB:@MeasurableSet Ω m0 B)
    (F:Ω→ℝ) (hF:@StronglyMeasurable Ω ℝ _ m F) (C:ℝ) (hC:∀ω,|F ω|≤C):
    (∫ω,(B.indicator (fun _=>(1:ℝ)) ω-@clippedConditional Ω m0 m μ B ω)*F ω ∂μ)=0:=by
  letI : MeasurableSpace Ω := m0
  let f:=B.indicator (fun _=>(1:ℝ))
  let c:=@clippedConditional Ω m0 m μ B
  let g:=fun ω=>f ω-c ω
  have hf:Integrable f μ:=(integrable_const 1).indicator hB
  have hc:Integrable c μ:=Integrable.of_bound ((clippedConditional_measurable m μ B).mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable 1
    (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (clippedConditional_bounds m μ B ω).1];exact (clippedConditional_bounds m μ B ω).2)
  have hg:Integrable g μ:=hf.sub hc
  have h0(A:Set Ω)(hA:@MeasurableSet Ω m A):(∫ω in A,g ω ∂μ)=0:=by
    have H:=setIntegral_condExp (μ:=μ) (f:=f) (s:=A) hm hf hA
    have hcE:c=ᵐ[μ] @condExp Ω ℝ m m0 _ _ _ μ f:=clippedConditional_exactAE m hm μ B hB
    rw [←integral_congr_ae (ae_restrict_of_ae hcE)] at H
    change (∫ω in A,f ω-c ω ∂μ)=0
    rw [integral_sub hf.integrableOn hc.integrableOn,←H,sub_self]
  have hGF:Integrable (fun ω=>F ω*g ω) μ:=hg.bdd_mul' (hF.mono hm).aestronglyMeasurable (Eventually.of_forall fun ω=>by simpa [Real.norm_eq_abs] using hC ω)
  have H:=actualPalmIntegrablePastMultiplierZero hm μ g hg h0 F hF hGF
  simpa [g,f,c,mul_comm] using H
#print axioms clippedConditional_orthogonal
end
end ASEP1D
