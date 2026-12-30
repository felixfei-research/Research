import ASEP1DGeneralRankControl
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem localAnchorVacancy_energy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*(∫η in anchorVacancySet L,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤
      generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F:=
  ((generalRankControl_spec S p δ hControl L hL).2.2 ρ hρ hρ1 F hF C hC).1
theorem markedRestore_globalEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z:ℤ) (hz:z≠0) (hZ:|z|≤L):
    δ*(∫η,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2 ∂palmMeasure ρ hρ hρ1)≤
      ((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*(generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F):=
  ((generalRankControl_spec S p δ hControl L hL).2.2 ρ hρ hρ1 F hF C hC).2 u z hz hZ
#print axioms localAnchorVacancy_energy_general
#print axioms markedRestore_globalEnergy_general
end
end ASEP1D
