import ASEPFiniteRangeArbitrarySupportMarkedFCLTCovarianceData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCarrierCylinderGeneratorExact (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderGenerator ρ (asepFiniteRangeSymmetricCarrier S)
      (asepFiniteRangeCarrierRate S p hp hpos).rate V g=asepFiniteRangeCylinderGenerator ρ S p V g:=by
  funext B
  unfold asepFiniteRangeCylinderGenerator
  rw [←Finset.sum_subset (asepFiniteRangeCarrierSubset S) (fun z hz hzs=>by simp [asepFiniteRangeCarrierAddedRateZero S p hp hpos z hzs])]
  apply Finset.sum_congr rfl
  intro z hz
  rw [asepFiniteRangeCarrierOriginalRate S p hp hpos z hz]

theorem asepFiniteRangeCarrierCylinderReflectedGeneratorExact (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderReflectedGenerator ρ (asepFiniteRangeSymmetricCarrier S)
      (asepFiniteRangeCarrierRate S p hp hpos).rate V g=asepFiniteRangeCylinderReflectedGenerator ρ S p V g:=by
  funext B
  unfold asepFiniteRangeCylinderReflectedGenerator
  rw [←Finset.sum_subset (asepFiniteRangeCarrierSubset S) (fun z hz hzs=>by simp [asepFiniteRangeCarrierAddedRateZero S p hp hpos z hzs])]
  apply Finset.sum_congr rfl
  intro z hz
  rw [asepFiniteRangeCarrierOriginalRate S p hp hpos z hz]

#print axioms asepFiniteRangeCarrierCylinderGeneratorExact
#print axioms asepFiniteRangeCarrierCylinderReflectedGeneratorExact
end
end ASEPTwoPin
