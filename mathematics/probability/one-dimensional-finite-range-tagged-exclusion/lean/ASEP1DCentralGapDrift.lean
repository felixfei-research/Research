import ASEP1DCentralGapNegativeArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem centralGap_inward_right (η:ℤ→Bool) (hη:labTwoSided η) (z:ℤ)
    (hz:0<z) (hN:z≤(gapSequence η 0:ℤ)):
    (gapSequence (orderArrowUpdate η 0 z) 0:ℤ)-(gapSequence η 0:ℤ)= -z:=by
  have hv:=centralGap_arrow_large_vacancy η hη z hz hN
  have H:=centralGap_arrow_delta η hη 0 z ⟨by simp [palmOccupation],by simpa using hv⟩
  have hb:orderPosition η 1=(gapSequence η 0:ℤ)+1:=by have Q:=orderPosition_step η 0;simpa [orderPosition_zero] using Q
  rw [orderArrowShift_farZero _ _ z (by rw [zero_sub,abs_neg,abs_of_pos hz,abs_of_nonneg (by omega:0≤orderPosition η 1)];omega),
      orderArrowShift_clearRight _ z hz (palmOccupation_twoSided η hη) (by simp [palmOccupation]) (fun x hx hx'=>centralGap_arrow_large_vacancy η hη x hx (hx'.trans hN))] at H
  omega
def centralGapDelta (η:ℤ→Bool) (u z:ℤ):ℤ:=(gapSequence (orderArrowUpdate η u z) 0:ℤ)-(gapSequence η 0:ℤ)
theorem centralGap_directionDrift (η:ℤ→Bool) (hη:labTwoSided η) (z:ℤ) (hz:z≠0)
    (hN:|z|≤(gapSequence η 0:ℤ)) (A:Finset ℤ) (hA0:0∈A) (hA1:orderPosition η 1∈A):
    ∑u∈A,centralGapDelta η u z≤0:=by
  have h(u:ℤ):centralGapDelta η u z≤(if u=orderPosition η 1 then z else 0)-(if u=0 then z else 0):=by
    by_cases hz':0<z
    · exact centralGap_positiveArrow_bound η hη u z hz' (by rw [abs_of_pos hz'] at hN;exact hN)
    · exact centralGap_negativeArrow_bound η hη u z (by omega) (by rw [abs_of_neg (by omega:z<0)] at hN;exact hN)
  calc
    _≤∑u∈A,((if u=orderPosition η 1 then z else 0)-(if u=0 then z else 0)):=Finset.sum_le_sum fun u hu=>h u
    _=0:=by rw [Finset.sum_sub_distrib];simp [hA0,hA1]
theorem centralGap_directionSquare (η:ℤ→Bool) (hη:labTwoSided η)
    (hN:1≤(gapSequence η 0:ℤ)) (A:Finset ℤ) (hA0:0∈A):
    1≤∑u∈A,(centralGapDelta η u 1)^2:=by
  have h:=centralGap_inward_right η hη 1 (by norm_num) hN
  have h1:centralGapDelta η 0 1= -1:=h
  have H:=Finset.single_le_sum (f:=fun u=>(centralGapDelta η u 1)^2) (fun u hu=>sq_nonneg _) hA0
  dsimp only at H
  rw [h1] at H
  norm_num at H
  exact H
#print axioms centralGap_inward_right
#print axioms centralGap_directionDrift
#print axioms centralGap_directionSquare
end
end ASEP1D
