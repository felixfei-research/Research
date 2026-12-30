import ASEP1DGapVacancyPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedPhysicalArrow_rooted (η:ℤ→Bool) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    markedArrowUpdate u z η=rootedEnv (ordinaryJump (palmOccupation η) u (u+z)) (if u=0 then z else 0):=by
  unfold markedArrowUpdate
  by_cases hU:u=0
  · subst u
    rw [if_pos rfl,if_pos rfl]
    have hg':η (squeeze z)=false:=by simpa [palmOccupation,hz] using hv
    ext x
    have H:=acceptedTagLabUpdate 0 z hz η hg' (z+unsqueeze x)
    unfold labOccupation at H
    simp only [zero_add,sub_zero,add_sub_cancel_left] at H
    simpa [rootedEnv,palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze,ordinaryJump] using H
  · rw [if_neg hU,if_neg hU]
    have hV:u+z≠0:=by intro H;rw [H] at hv;simp [palmOccupation] at hv
    have H1:η (squeeze u)=true:=by simpa [palmOccupation,hU] using hu
    have H2:η (squeeze (u+z))=false:=by simpa [palmOccupation,hV] using hv
    have hGate:bulkGate z u η=true:=by simp [bulkGate,hU,show u≠ -z by omega,H1,H2]
    ext x
    have H:=acceptedBulkOccupation z u (unsqueeze x) hz η hGate
    have H':bulkUpdate z u η x=if unsqueeze x=u then false else if unsqueeze x=u+z then true else η x:=by
      simpa only [show ∀ξ:ℤ→Bool,palmOccupation ξ (unsqueeze x)=ξ x by intro ξ;simp [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]] using H
    rw [H']
    unfold rootedEnv ordinaryJump
    rw [zero_add]
    by_cases hX:unsqueeze x=u
    · rw [if_pos hX,if_neg (by omega),if_pos hX]
    · rw [if_neg hX]
      by_cases hY:unsqueeze x=u+z
      · rw [if_pos hY,if_pos hY]
      · rw [if_neg hY,if_neg hY,if_neg hX]
        simp [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]
theorem markedPhysicalArrow_twoSided (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    labTwoSided (markedArrowUpdate u z η):=by
  rw [markedPhysicalArrow_rooted η u z hz hu hv]
  exact rootedEnv_twoSided _ _ (ordinaryJump_twoSided _ _ _ (palmOccupation_twoSided η hη))
#print axioms markedPhysicalArrow_rooted
#print axioms markedPhysicalArrow_twoSided
end
end ASEP1D
