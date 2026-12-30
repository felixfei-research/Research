import ASEP1DOrderArrowRerootCommute
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem orderArrowUpdate_position_outside (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false)
    (hout:orderPosition η j<min u (u+z)∨max u (u+z)<orderPosition η j):
    orderArrowShift (palmOccupation η) u z+orderPosition (orderArrowUpdate η u z) j=orderPosition η j:=by
  let ζ:=palmOccupation η
  let ξ:=ordinaryJump ζ u (u+z)
  let d:=orderArrowShift ζ u z
  let θ:=orderArrowUpdate η u z
  let X:=orderPosition η j
  have hd:=orderArrowShift_spec ζ u z (palmOccupation_twoSided η hη) (by simp [ζ,palmOccupation]) hu hv
  have hξ:=ordinaryJump_twoSided ζ u (u+z) (palmOccupation_twoSided η hη)
  have hθ:θ=rootedEnv ξ d:=if_pos ⟨hu,hv⟩
  have hθI:labTwoSided θ:=by rw [hθ];exact rootedEnv_twoSided ξ d hξ
  have hθP:palmOccupation θ=fun x=>ξ (d+x):=by rw [hθ];exact funext (rootedEnv_palm ξ d hd.1)
  let Y:=d+orderPosition θ j
  have hY:ξ Y=true:=by have H:=orderPosition_occupied θ hθI.1 hθI.2 j;rwa [hθP] at H
  have hYj:orderedIntervalCount ξ d Y=j:=by
    have H:=orderPosition_count θ hθI.1 hθI.2 j
    rw [hθP,orderedIntervalCount_translate,add_zero] at H;exact H
  have hX:ζ X=true:=orderPosition_occupied η hη.1 hη.2 j
  have hX':ξ X=true:=by unfold ξ ordinaryJump;rw [if_neg (by unfold X;omega:X≠u+z),if_neg (by unfold X;omega:X≠u),hX]
  have hj:jumpCurrent X u (u+z)=0:=by
    change X<min u (u+z)∨max u (u+z)<X at hout
    rw [jumpCurrent_crossing_sign];split_ifs <;> omega
  have hXj:orderedIntervalCount ξ d X=j:=by
    have HX:orderedIntervalCount ζ 0 X=j:=orderPosition_count η hη.1 hη.2 j
    have HC:=orderedIntervalCount_add ζ 0 d X
    have HD:orderedIntervalCount ζ 0 d-jumpCurrent d u (u+z)=0:=hd.2.1
    have HB:=localCutConservation ζ u (u+z) d X hu hv
    change orderedIntervalCount ξ d X-orderedIntervalCount ζ d X=jumpCurrent d u (u+z)-jumpCurrent X u (u+z) at HB
    omega
  obtain ⟨x,hx,huniq⟩:=rootedLabel_unique ξ d hd.1 hξ j
  exact (huniq Y ⟨hY,hYj⟩).trans (huniq X ⟨hX',hXj⟩).symm
theorem orderArrowUpdate_gap_outside (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ)
    (hout1:orderPosition η j<min u (u+z)∨max u (u+z)<orderPosition η j)
    (hout2:orderPosition η (j+1)<min u (u+z)∨max u (u+z)<orderPosition η (j+1)):
    gapSequence (orderArrowUpdate η u z) j=gapSequence η j:=by
  by_cases h:palmOccupation η u=true∧palmOccupation η (u+z)=false
  · have H1:=orderArrowUpdate_position_outside η hη u z j h.1 h.2 hout1
    have H2:=orderArrowUpdate_position_outside η hη u z (j+1) h.1 h.2 hout2
    have H3:=orderPosition_step (orderArrowUpdate η u z) j
    have H4:=orderPosition_step η j
    omega
  · have he:orderArrowUpdate η u z=η:=if_neg h
    rw [he]
#print axioms orderArrowUpdate_position_outside
#print axioms orderArrowUpdate_gap_outside
end
end ASEP1D
