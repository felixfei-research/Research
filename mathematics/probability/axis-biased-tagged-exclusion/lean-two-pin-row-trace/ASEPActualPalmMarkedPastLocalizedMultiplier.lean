import ASEPActualPalmMarkedCylinderBracketCoefficient
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmBoundedPastMultiplierLocalizedZero {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (g:Ω→ℝ) (hg:Integrable g μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a ∂μ=0)
    (f:Ω→ℝ) (hf:@StronglyMeasurable Ω ℝ _ m₀ f) (C:ℝ) (hC:0≤C) (hbound:∀ᵐa∂μ,|f a|≤C)
    (B:Set Ω) (hB:@MeasurableSet Ω m₀ B):
    (∫a in B,f a*g a ∂μ)=0:=by
  apply actualPalmBoundedPastMultiplierZero hm (μ.restrict B) g hg.integrableOn _ f hf C hC
    (ae_restrict_of_ae hbound)
  intro A hA
  rw [Measure.restrict_restrict (hm A hA)]
  exact h0 (A∩B) (@MeasurableSet.inter _ m₀ A B hA hB)

#print axioms actualPalmBoundedPastMultiplierLocalizedZero
end
end ASEPTwoPin
