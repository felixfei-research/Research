import ASEP1DRankFluxGraphEnergy
import ASEP1DRankFluxDifferenceEnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankFlux_difference_graphEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F G:LineCylinderSpace):
    δ*(∫η,(actualRankFlux S p F.1 η-actualRankFlux S p G.1 η)^2 ∂palmMeasure ρ hρ hρ1)≤
      2*rankFluxConstantB_general S p δ L*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 (F-G)) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ (F-G)))):=by
  obtain ⟨hF,⟨C,hC⟩,_⟩:=F.2
  obtain ⟨hG,⟨D,hD⟩,_⟩:=G.2
  apply (actualRankFlux_difference_energy_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ F.1 G.1 hF hG C D hC hD).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (rankFluxConstantB_nonneg_general S p δ L))
  exact lineMarkedGeneratorEnergy_dominates S hS0 ρ hρ hρ1 p hp hpos L _ hL hZ (F-G)
#print axioms actualRankFlux_difference_graphEnergy_general
end
end ASEP1D
