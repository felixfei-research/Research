import ASEP1DRankFluxDifferenceEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem lineMarkedGeneratorEnergy_dominates (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L K:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    markedFiniteEnergy ρ hρ hρ1 S p K F.1≤
       -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ F)):=by
  let R:=max K (physicalCylinderRadius F)
  have hR:0≤R:=(physicalCylinderRadius_spec F).1.trans (le_max_right _ _)
  have hRF:=physicalSupport_mono _ R (le_max_right _ _) _ (physicalCylinderRadius_spec F).2
  rw [lineMarkedGeneratorEnergy_eq S hS ρ hρ hρ1 p hp hpos L R hL hR hZ F hRF]
  exact markedFiniteEnergy_mono ρ hρ hρ1 S p hp K (R+L) (by have H:K≤R:=le_max_left _ _;omega) F.1
theorem actualRankFlux_difference_graphEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F G:LineCylinderSpace):
    δ*(∫η,(actualRankFlux S p F.1 η-actualRankFlux S p G.1 η)^2 ∂palmMeasure ρ hρ hρ1)≤
      2*rankFluxConstantB S p L*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 (F-G)) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ (F-G)))):=by
  obtain ⟨hF,⟨C,hC⟩,_⟩:=F.2
  obtain ⟨hG,⟨D,hD⟩,_⟩:=G.2
  apply (actualRankFlux_difference_energy ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ F.1 G.1 hF hG C D hC hD).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (rankFluxConstantB_nonneg S p L))
  exact lineMarkedGeneratorEnergy_dominates S hS0 ρ hρ hρ1 p hp hpos L _ hL hZ (F-G)
#print axioms lineMarkedGeneratorEnergy_dominates
#print axioms actualRankFlux_difference_graphEnergy
end
end ASEP1D
