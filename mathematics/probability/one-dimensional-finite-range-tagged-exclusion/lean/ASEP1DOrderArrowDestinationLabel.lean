import ASEP1DNearestOrderMarkedAgreement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderArrowUpdate_label_at (η:ℤ→Bool) (hη:labTwoSided η) (u z x j:ℤ)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false)
    (hx:ordinaryJump (palmOccupation η) u (u+z) x=true)
    (hj:orderedIntervalCount (palmOccupation η) 0 x-jumpCurrent x u (u+z)=j):
    orderArrowShift (palmOccupation η) u z+orderPosition (orderArrowUpdate η u z) j=x:=by
  let ζ:=palmOccupation η
  let d:=orderArrowShift ζ u z
  let ξ:=ordinaryJump ζ u (u+z)
  let θ:=orderArrowUpdate η u z
  have hd:=orderArrowShift_spec ζ u z (palmOccupation_twoSided η hη) (by simp [ζ,palmOccupation]) hu hv
  have hξ:=ordinaryJump_twoSided ζ u (u+z) (palmOccupation_twoSided η hη)
  have hθI:=orderArrowUpdate_twoSided η u z hη
  have hθP:palmOccupation θ=fun y=>ξ (d+y):=by
    unfold θ orderArrowUpdate
    rw [if_pos ⟨hu,hv⟩]
    exact funext fun y=>rootedEnv_palm ξ d hd.1 y
  let Y:=d+orderPosition θ j
  have hY:ξ Y=true:=by have H:=orderPosition_occupied θ hθI.1 hθI.2 j;rwa [hθP] at H
  have hYj:orderedIntervalCount ξ d Y=j:=by
    have H:=orderPosition_count θ hθI.1 hθI.2 j
    rw [hθP,orderedIntervalCount_translate,add_zero] at H
    exact H
  have hxj:orderedIntervalCount ξ d x=j:=by
    have H:=orderedIntervalCount_add ζ 0 d x
    have HC:=localCutConservation ζ u (u+z) d x hu hv
    change orderedIntervalCount ξ d x-orderedIntervalCount ζ d x=jumpCurrent d u (u+z)-jumpCurrent x u (u+z) at HC
    change orderedIntervalCount ζ 0 x-jumpCurrent x u (u+z)=j at hj
    have HD:=hd.2.1
    change orderedIntervalCount ζ 0 d-jumpCurrent d u (u+z)=0 at HD
    omega
  obtain ⟨y,hy,huniq⟩:=rootedLabel_unique ξ d hd.1 hξ j
  exact (huniq Y ⟨hY,hYj⟩).trans (huniq x ⟨hx,hxj⟩).symm
theorem nearestOrderDestinationLabel (η:ℤ→Bool) (hη:labTwoSided η) (i z:ℤ) (hz:|z|=1)
    (hv:palmOccupation η (orderPosition η i+z)=false):
    orderedIntervalCount (palmOccupation η) 0 (orderPosition η i+z)-jumpCurrent (orderPosition η i+z) (orderPosition η i) (orderPosition η i+z)=i:=by
  let ζ:=palmOccupation η
  let u:=orderPosition η i
  have H:=orderedIntervalCount_add ζ 0 u (u+z)
  have Hu:orderedIntervalCount ζ 0 u=i:=orderPosition_count η hη.1 hη.2 i
  have ho:ζ u=true:=orderPosition_occupied η hη.1 hη.2 i
  change ζ (u+z)=false at hv
  change orderedIntervalCount ζ 0 (u+z)-jumpCurrent (u+z) u (u+z)=i
  have E:=nearestAbs_one z hz
  rcases E with rfl|rfl
  · have Hc:orderedIntervalCount ζ u (u+1)=0:=by
      rw [intervalCount_right ζ u (u+1) (by omega),show Finset.Ioc u (u+1)={u+1} by ext x;simp;omega,Finset.sum_singleton,occupationInt,hv]
      rfl
    have HJ:jumpCurrent (u+1) u (u+1)=0:=by rw [jumpCurrent_crossing_sign];split_ifs<;>omega
    omega
  · have Hc:orderedIntervalCount ζ u (u+ -1)= -1:=by
      rw [intervalCount_left ζ u (u+ -1) (by omega),show Finset.Ioc (u+ -1) u={u} by ext x;simp;omega,Finset.sum_singleton,occupationInt,ho]
      rfl
    have HJ:jumpCurrent (u+ -1) u (u+ -1)= -1:=by rw [jumpCurrent_crossing_sign];split_ifs<;>omega
    omega
#print axioms orderArrowUpdate_label_at
#print axioms nearestOrderDestinationLabel
end
end ASEP1D
