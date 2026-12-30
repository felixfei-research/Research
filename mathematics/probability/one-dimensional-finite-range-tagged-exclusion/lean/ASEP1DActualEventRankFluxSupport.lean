import ASEP1DActualEventRankFluxReroot
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalRankFlux_zeroLeft (η:ℤ→Bool) (u z j:ℤ) (F:(ℤ→Bool)→ℝ)
    (h:orderPosition η j<min u (u+z)):physicalRankFlux η u z F j=0:=by
  unfold physicalRankFlux
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with H
  · apply physicalRankCorrection_outsideInterval
    left
    exact lt_of_le_of_lt ((orderPosition_strictMono η).monotone H) h
  · rfl
theorem physicalRankFlux_zeroRight (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false) (F:(ℤ→Bool)→ℝ)
    (h:max u (u+z)<orderPosition η (j+1)):physicalRankFlux η u z F j=0:=by
  unfold physicalRankFlux
  calc
    _=∑i∈physicalRankBlock u z,physicalRankCorrection η u z F i:=by
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs with H
      · rfl
      · symm
        apply physicalRankCorrection_outsideInterval
        right
        exact lt_of_lt_of_le h ((orderPosition_strictMono η).monotone (show j+1 ≤ i by omega))
    _=0:=physicalRankCorrection_sum_zero η hη u z hz hu hv F
theorem physicalRankFlux_nonzero_inside (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false) (F:(ℤ→Bool)→ℝ)
    (h:physicalRankFlux η u z F j≠0):
    min u (u+z)≤orderPosition η j∧orderPosition η (j+1)≤max u (u+z):=by
  constructor
  · by_contra! H
    exact h (physicalRankFlux_zeroLeft η u z j F H)
  · by_contra! H
    exact h (physicalRankFlux_zeroRight η hη u z j hz hu hv F H)
theorem physicalRankFlux_farZero (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false) (F:(ℤ→Bool)→ℝ)
    (h:|z| < |u-orderPosition η j|):physicalRankFlux η u z F j=0:=by
  by_contra! H
  have HP:=physicalRankFlux_nonzero_inside η hη u z j hz hu hv F H
  have HM:=orderPosition_strictMono η (show j<j+1 by omega)
  have h1:|u-orderPosition η j|≤|z|:=by
    rw [abs_le]
    by_cases hz0:0≤z
    · rw [abs_of_nonneg hz0];omega
    · rw [abs_of_nonpos (by omega:z≤0)];omega
  omega
#print axioms physicalRankFlux_zeroLeft
#print axioms physicalRankFlux_zeroRight
#print axioms physicalRankFlux_nonzero_inside
#print axioms physicalRankFlux_farZero
end
end ASEP1D
