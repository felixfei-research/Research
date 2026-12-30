import ASEP1DMarkedPhysicalArrowRoot
import ASEP1DOrderArrowDestinationLabel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalTagNewRank_label (η:ℤ→Bool) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    let y:=if u=0 then z else 0
    ordinaryJump (palmOccupation η) u (u+z) y=true∧
      orderedIntervalCount (palmOccupation η) 0 y-jumpCurrent y u (u+z)=ordinaryRankIncrement (palmOccupation η) 0 u z:=by
  let ζ:=palmOccupation η
  let y:=if u=0 then z else 0
  by_cases hU:u=0
  · subst u
    have h0:ζ 0=true:=by simp [ζ,palmOccupation]
    have hv':ζ z=false:=by simpa [ζ] using hv
    have H:=tagRank_overtake ζ 0 z hz h0 hv
    have HC:=localCutConservation ζ 0 z 0 z h0 hv'
    change ordinaryJump ζ 0 (0+z) (if (0:ℤ)=0 then z else 0)=true∧
      orderedIntervalCount ζ 0 (if (0:ℤ)=0 then z else 0)-jumpCurrent (if (0:ℤ)=0 then z else 0) 0 (0+z)=ordinaryRankIncrement ζ 0 0 z
    simp only [if_true,zero_add]
    refine ⟨ordinaryJump_destination ζ 0 z,?_⟩
    unfold ordinaryRankIncrement
    rw [if_pos rfl,zero_add]
    simp only [zero_add] at H
    omega
  · have hV:u+z≠0:=by intro H;rw [H] at hv;simp [palmOccupation] at hv
    change ordinaryJump ζ u (u+z) (if u=0 then z else 0)=true∧
      orderedIntervalCount ζ 0 (if u=0 then z else 0)-jumpCurrent (if u=0 then z else 0) u (u+z)=ordinaryRankIncrement ζ 0 u z
    rw [if_neg hU]
    refine ⟨?_,?_⟩
    · simp [ordinaryJump,Ne.symm hU,Ne.symm hV,ζ,palmOccupation]
    · rw [orderedIntervalCount_same,zero_sub,ordinaryRankIncrement,if_neg (Ne.symm hU)]
theorem markedOrderArrow_rankRelation (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    markedArrowUpdate u z η=orderReroot (orderArrowUpdate η u z) (ordinaryRankIncrement (palmOccupation η) 0 u z):=by
  let ζ:=palmOccupation η
  let θ:=orderArrowUpdate η u z
  let d:=orderArrowShift ζ u z
  let y:=if u=0 then z else 0
  let r:=ordinaryRankIncrement ζ 0 u z
  obtain ⟨hy,hyr⟩:=physicalTagNewRank_label η u z hz hu hv
  have hpos:=orderArrowUpdate_label_at η hη u z y r hu hv hy hyr
  have hθI:=orderArrowUpdate_twoSided η u z hη
  have hθP:palmOccupation θ=fun x=>ordinaryJump ζ u (u+z) (d+x):=by
    unfold θ orderArrowUpdate
    rw [if_pos ⟨hu,hv⟩]
    have H:=orderArrowShift_spec ζ u z (palmOccupation_twoSided η hη) (by simp [ζ,palmOccupation]) hu hv
    exact funext fun v=>rootedEnv_palm _ _ H.1 v
  rw [markedPhysicalArrow_rooted η u z hz hu hv]
  ext x
  change ordinaryJump ζ u (u+z) (y+unsqueeze x)=orderReroot θ r x
  unfold orderReroot
  rw [hθP]
  congr 1
  change d+orderPosition θ r=y at hpos
  omega
#print axioms physicalTagNewRank_label
#print axioms markedOrderArrow_rankRelation
end
end ASEP1D
