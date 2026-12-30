import ASEP1DRankFluxHilbert
import ASEP1DRankFluxGraphEnergyGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankFluxToLp_difference_graphEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F G:LineCylinderSpace):
    δ*‖actualRankFluxToLp ρ hρ hρ1 S p F-actualRankFluxToLp ρ hρ hρ1 S p G‖^2≤
      2*rankFluxConstantB_general S p δ L*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 (F-G)) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ (F-G)))):=by
  rw [actualRankFluxToLp_difference_norm]
  exact actualRankFlux_difference_graphEnergy_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos F G
#print axioms actualRankFluxToLp_difference_graphEnergy_general
end
end ASEP1D
