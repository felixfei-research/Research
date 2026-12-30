import ASEP1DGeneratingNearestBranch
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem centralGap_directionSquare_general (η:ℤ→Bool) (hη:labTwoSided η) (z:ℤ) (hz:z≠0)
    (hN:|z|≤(gapSequence η 0:ℤ)) (A:Finset ℤ) (hA0:0∈A) (hA1:orderPosition η 1∈A):
    1≤∑u∈A,(centralGapDelta η u z)^2:=by
  by_cases h:0<z
  · have h1:centralGapDelta η 0 z= -z:=centralGap_inward_right η hη z h (by simpa [abs_of_pos h] using hN)
    have H:=Finset.single_le_sum (f:=fun u=>(centralGapDelta η u z)^2) (fun u _=>sq_nonneg _) hA0
    dsimp only at H
    rw [h1] at H
    have hz1:1≤z:=by omega
    have hSq:1≤(-z)^2:=by nlinarith [mul_nonneg (show 0≤z-1 by omega) (show 0≤z+1 by omega)]
    exact hSq.trans H
  · have hzneg:z<0:=by omega
    let b:=orderPosition η 1
    have hb:b=(gapSequence η 0:ℤ)+1:=by have H:=orderPosition_step η 0;simpa [b,orderPosition_zero] using H
    have hb0:b≠0:=by omega
    have H:=centralGap_negativeArrow_bound η hη b z hzneg (by simpa [abs_of_neg hzneg] using hN)
    have H1:centralGapDelta η b z≤z:=by simpa [centralGapDelta,b,hb0,show orderPosition η 1≠0 from hb0] using H
    have H2:centralGapDelta η b z≤ -1:=by omega
    have hSq:1≤(centralGapDelta η b z)^2:=by nlinarith [mul_nonneg (show 0≤ -centralGapDelta η b z-1 by omega) (show 0≤ -centralGapDelta η b z+1 by omega)]
    exact hSq.trans (Finset.single_le_sum (fun u _=>sq_nonneg (centralGapDelta η u z)) hA1)
#print axioms centralGap_directionSquare_general
end
end ASEP1D
