import ASEP1DMarkedSignedIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem markedArrow_signedSimulationEnergy (S:Finset ℤ) (p:ℤ→ℝ) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b)
    (u z:ℤ) (hz:z≠0):
    ∃B:ℤ,∃C:ℝ,0≤B∧0≤C∧∀(ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (M:ℝ) (hM:∀η,|F η|≤M),
    (∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1)≤
      C*∑e∈signedArrowAlphabet S p B,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1:=by
  obtain ⟨B,N,hB,H⟩:=markedArrow_signedUniformSimulation S p hgen hdiv u z hz
  refine ⟨B,(2:ℝ)^N*(signedWordFactor S p B N:ℝ),hB,by positivity,?_⟩
  intro ρ hρ hρ1 F hF M hM
  have hpoint(η:ℤ→Bool):markedArrowCost u z F η≤(2:ℝ)^N*signedWordCost S p B F N η:=by
    obtain ⟨n,hn,h⟩:=H η
    have H1:=signedMarkedPath_cost S p B F h
    have H2:=signedWordCost_monotone S p B F η hn
    exact H1.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) H2 (signedWordCost_nonneg S p B F n η) (by positivity))
  have hI:=boundedDifference_square_integrable ρ hρ hρ1 F hF M hM _ _ (markedArrowUpdate_measurable u z) measurable_id
  have hJ:Integrable (fun η=>(2:ℝ)^N*signedWordCost S p B F N η) (palmMeasure ρ hρ hρ1):=(signedWordCost_integrable ρ hρ hρ1 S p B F hF M hM N).const_mul _
  have H1:=integral_mono (show Integrable (markedArrowCost u z F) (palmMeasure ρ hρ hρ1) from hI) hJ hpoint
  rw [integral_const_mul,signedWordCost_integral ρ hρ hρ1 S p B F hF M hM] at H1
  exact H1.trans_eq (by ring)
#print axioms markedArrow_signedSimulationEnergy
end
end ASEP1D
