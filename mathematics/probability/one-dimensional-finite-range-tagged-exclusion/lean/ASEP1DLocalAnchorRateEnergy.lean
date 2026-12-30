import ASEP1DLocalAnchorEnergyComparison
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def localAnchorRateConstant (R:ℤ) (M:ℕ):ℝ:=(2:ℝ)^(2*M+3)*(localWordFactor (R+4*(M:ℤ)+2) (2*M+3):ℝ)
theorem localAnchorRateConstant_nonneg (R:ℤ) (M:ℕ):0≤localAnchorRateConstant R M:=by unfold localAnchorRateConstant;positivity
theorem localAnchorRateEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (R:ℤ) (hR:0≤R) (M:ℕ) (E:Set (ℤ→Bool)) (hE:MeasurableSet E) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (hLoc:∀η∈E,labTwoSided η∧∃k:ℤ,0<gapSequence η k∧gapSequence η 0+k.natAbs≤M∧
        ∀j,min k 0≤j→j≤max k 1→|orderPosition η j|≤R):
    δ*(∫η in E,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤
      localAnchorRateConstant R M*markedFiniteEnergy ρ hρ hρ1 S p (R+4*(M:ℤ)+2) F:=by
  have H:=localAnchorEnergy_comparison ρ hρ hρ1 R hR M E hE F hF C hC hLoc
  have H2:=localArrowAlphabet_rateDomination ρ hρ hρ1 S p hp δ hδ.le (R+4*(M:ℤ)+2) F hS hP
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*(localAnchorRateConstant R M*(∑e∈localArrowAlphabet (R+4*(M:ℤ)+2),∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1))≤_
  rw [←mul_assoc,mul_comm δ _,mul_assoc]
  exact mul_le_mul_of_nonneg_left H2 (localAnchorRateConstant_nonneg R M)
#print axioms localAnchorRateConstant_nonneg
#print axioms localAnchorRateEnergy
end
end ASEP1D
