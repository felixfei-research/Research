import ASEP1DOrderArrowPositionTransport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem centralGap_arrow_delta (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ)
    (hgate:palmOccupation η u=true∧palmOccupation η (u+z)=false):
    (gapSequence (orderArrowUpdate η u z) 0:ℤ)-(gapSequence η 0:ℤ)=
      orderArrowShift (palmOccupation (orderReroot η 1)) (u-orderPosition η 1) z-orderArrowShift (palmOccupation η) u z:=by
  have H:=orderArrow_position_transport η hη u z 1 hgate
  have A:=orderPosition_step η 0
  have B:=orderPosition_step (orderArrowUpdate η u z) 0
  rw [orderPosition_zero] at A B
  norm_num at A B
  omega
theorem centralGap_arrow_large_vacancy (η:ℤ→Bool) (hη:labTwoSided η) (x:ℤ)
    (hx:0<x) (hx':x≤(gapSequence η 0:ℤ)):
    palmOccupation η x=false:=by
  apply orderPosition_between_vacant η hη.1 hη.2 0 x
  · simpa only [orderPosition_zero] using hx
  · change x<orderPosition η 1
    have H:=orderPosition_step η 0
    rw [orderPosition_zero] at H
    norm_num at H
    omega
#print axioms centralGap_arrow_delta
#print axioms centralGap_arrow_large_vacancy
end
end ASEP1D
