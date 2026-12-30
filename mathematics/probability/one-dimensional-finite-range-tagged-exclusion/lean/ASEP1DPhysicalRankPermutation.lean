import ASEP1DAmbientMarkedCylinderFormComparison
import ASEP1DOrderArrowDestinationLabel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def physicalLabelRank (η:ℤ→Bool) (u z j:ℤ):ℤ:=
  j+ordinaryRankIncrement (palmOccupation η) (orderPosition η j) u z
theorem physicalLabelRank_position (η:ℤ→Bool) (hη:labTwoSided η) (u z j:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    orderArrowShift (palmOccupation η) u z+orderPosition (orderArrowUpdate η u z) (physicalLabelRank η u z j)=
      (if orderPosition η j=u then u+z else orderPosition η j):=by
  let ζ:=palmOccupation η
  let X:=orderPosition η j
  let Y:=if X=u then u+z else X
  have hX:ζ X=true:=orderPosition_occupied η hη.1 hη.2 j
  have hC:orderedIntervalCount ζ 0 X=j:=orderPosition_count η hη.1 hη.2 j
  have hXV:X≠u+z:=by intro he;rw [he] at hX;change ζ (u+z)=false at hv;rw [hv] at hX;contradiction
  apply orderArrowUpdate_label_at η hη u z Y _ hu hv
  · unfold Y
    split_ifs with ha
    · exact ordinaryJump_destination ζ u (u+z)
    · unfold ordinaryJump
      rw [if_neg hXV,if_neg ha]
      exact hX
  · change orderedIntervalCount ζ 0 Y-jumpCurrent Y u (u+z)=j+ordinaryRankIncrement ζ X u z
    unfold Y ordinaryRankIncrement
    by_cases ha:X=u
    · rw [if_pos ha,if_pos ha]
      have H:=tagRank_overtake ζ u z hz hu hv
      have HC:=localCutConservation ζ u (u+z) u (u+z) hu hv
      have HJ:orderedIntervalCount ζ 0 u+orderedIntervalCount ζ u (u+z)=orderedIntervalCount ζ 0 (u+z):=orderedIntervalCount_add _ _ _ _
      rw [ha] at hC
      omega
    · rw [if_neg ha,if_neg ha,hC]
      ring
theorem physicalLabelRank_injective (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    Function.Injective (physicalLabelRank η u z):=by
  intro j k h
  have H1:=physicalLabelRank_position η hη u z j hz hu hv
  have H2:=physicalLabelRank_position η hη u z k hz hu hv
  rw [h,H2] at H1
  have hj:=orderPosition_occupied η hη.1 hη.2 j
  have hk:=orderPosition_occupied η hη.1 hη.2 k
  have hjv:orderPosition η j≠u+z:=by intro h;rw [h,hv] at hj;contradiction
  have hkv:orderPosition η k≠u+z:=by intro h;rw [h,hv] at hk;contradiction
  apply (orderPosition_strictMono η).injective
  split_ifs at H1 <;> omega
theorem physicalLabelRank_surjective (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    Function.Surjective (physicalLabelRank η u z):=by
  intro k
  let θ:=orderArrowUpdate η u z
  let ζ:=palmOccupation η
  let d:=orderArrowShift ζ u z
  let Y:=d+orderPosition θ k
  have hθ:=orderArrowUpdate_twoSided η u z hη
  have hθP:palmOccupation θ=fun x=>ordinaryJump ζ u (u+z) (d+x):=by
    unfold θ orderArrowUpdate
    rw [if_pos ⟨hu,hv⟩]
    have H:=orderArrowShift_spec ζ u z (palmOccupation_twoSided η hη) (by simp [ζ,palmOccupation]) hu hv
    exact funext fun x=>rootedEnv_palm _ _ H.1 x
  have hY:ordinaryJump ζ u (u+z) Y=true:=by
    have H:=orderPosition_occupied θ hθ.1 hθ.2 k
    rwa [hθP] at H
  have hYu:Y≠u:=by intro h;rw [h] at hY;unfold ordinaryJump at hY;rw [if_neg (by omega:u≠u+z),if_pos rfl] at hY;contradiction
  let X:=if Y=u+z then u else Y
  have hX:ζ X=true:=by
    unfold X
    split_ifs with H
    · exact hu
    · unfold ordinaryJump at hY
      rwa [if_neg H,if_neg hYu] at hY
  obtain ⟨j,hj⟩:∃j:ℤ,orderPosition η j=X:=((orderPosition_enumerates η hη.1 hη.2 X).mp hX).exists
  refine ⟨j,(orderPosition_strictMono θ).injective ?_⟩
  have H:=physicalLabelRank_position η hη u z j hz hu hv
  change d+orderPosition θ (physicalLabelRank η u z j)=_ at H
  rw [hj] at H
  have HY:(if X=u then u+z else X)=Y:=by
    unfold X
    split_ifs <;> omega
  rw [HY] at H
  unfold Y at H
  omega
#print axioms physicalLabelRank_position
#print axioms physicalLabelRank_injective
#print axioms physicalLabelRank_surjective
end
end ASEP1D
