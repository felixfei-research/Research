import ASEP1DMarkedEnergyFinite
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem nearestAbs_one (z:ℤ) (hz:|z|=1):z=1∨z= -1:=by
  by_cases h:0≤z
  · rw [abs_of_nonneg h] at hz;exact Or.inl hz
  · rw [abs_of_neg (lt_of_not_ge h)] at hz;exact Or.inr (by omega)
theorem nearestTagRank_zero (ζ:ℤ→Bool) (z:ℤ) (hz:|z|=1):
    ordinaryRankIncrement ζ 0 0 z=0:=by
  rw [ordinaryRankIncrement,if_pos rfl]
  have H:=nearestAbs_one z hz
  have H1:Finset.Ioo (0:ℤ) 1=∅:=by ext x;simp;omega
  have H2:Finset.Ioo (-1:ℤ) 0=∅:=by ext x;simp;omega
  rcases H with rfl|rfl<;>norm_num [strictBetweenCount,H1,H2]
theorem nearestOrderArrowShift (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:|z|=1)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    orderArrowShift (palmOccupation η) u z=if u=0 then z else 0:=by
  let ζ:=palmOccupation η
  have h0:ζ 0=true:=by simp [ζ,palmOccupation]
  have h:=orderArrowShift_spec ζ u z (palmOccupation_twoSided η hη) h0 hu hv
  by_cases hU:u=0
  · subst u
    rw [if_pos rfl]
    symm
    apply h.2.2 z
    · simpa using ordinaryJump_destination ζ 0 z
    · have hv':ζ z=false:=by simpa [ζ] using hv
      have E:=nearestAbs_one z hz
      rcases E with rfl|rfl
      · rw [zero_add,intervalCount_right ζ 0 1 (by norm_num),show Finset.Ioc (0:ℤ) 1={1} by ext x;simp;omega]
        norm_num [jumpCurrent,leftIndicator,occupationInt,hv']
      · rw [zero_add,intervalCount_left ζ 0 (-1) (by norm_num),show Finset.Ioc (-1:ℤ) 0={0} by ext x;simp;omega]
        rw [Finset.sum_singleton,occupationInt,h0,if_pos rfl]
        norm_num [jumpCurrent,leftIndicator]
  · rw [if_neg hU]
    have hV:u+z≠0:=by intro H;rw [H] at hv;simp [palmOccupation] at hv
    have E:=nearestAbs_one z hz
    have H:0<min u (u+z)∨max u (u+z)<0:=by rcases E with rfl|rfl<;>omega
    exact if_pos H
theorem nearestMarkedOrderArrow_agreement (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:|z|=1):
    markedArrowUpdate u z η=orderArrowUpdate η u z:=by
  have hz0:z≠0:=by intro H;rw [H] at hz;norm_num at hz
  unfold markedArrowUpdate
  by_cases hU:u=0
  · subst u
    rw [if_pos rfl]
    by_cases hg:palmOccupation η z=false
    · have hg':η (squeeze z)=false:=by simpa [palmOccupation,hz0] using hg
      have E:=nearestOrderArrowShift η hη 0 z hz (by simp [palmOccupation]) (by simpa using hg)
      unfold orderArrowUpdate
      rw [if_pos ⟨by simp [palmOccupation],by simpa using hg⟩,E,if_pos rfl]
      ext x
      have H:=acceptedTagLabUpdate 0 z hz0 η hg' (z+unsqueeze x)
      unfold labOccupation at H
      simp only [zero_add,sub_zero,add_sub_cancel_left] at H
      simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze,ordinaryJump] using H
    · have hg':η (squeeze z)=true:=by
        have he:palmOccupation η z=true:=by cases E:palmOccupation η z<;>simp_all
        simpa [palmOccupation,hz0] using he
      ext x
      unfold tagUpdate orderArrowUpdate
      simp [hg',palmOccupation,hg]
  · rw [if_neg hU]
    by_cases hg:palmOccupation η u=true∧palmOccupation η (u+z)=false
    · have hV:u+z≠0:=by intro H;rw [H] at hg;have Z:=hg.2;simp [palmOccupation] at Z
      have E:=nearestOrderArrowShift η hη u z hz hg.1 hg.2
      rw [if_neg hU] at E
      have hGate:bulkGate z u η=true:=by
        have H1:η (squeeze u)=true:=by simpa [palmOccupation,hU] using hg.1
        have H2:η (squeeze (u+z))=false:=by simpa [palmOccupation,hV] using hg.2
        simp [bulkGate,hU,show u≠ -z by omega,H1,H2]
      unfold orderArrowUpdate
      rw [if_pos hg,E]
      ext x
      have H:=acceptedBulkOccupation z u (unsqueeze x) hz0 η hGate
      have H':bulkUpdate z u η x=if unsqueeze x=u then false else if unsqueeze x=u+z then true else η x:=by
        simpa only [show ∀ξ:ℤ→Bool,palmOccupation ξ (unsqueeze x)=ξ x by intro ξ; simp [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]] using H
      rw [H',zero_add]
      unfold ordinaryJump
      by_cases hX:unsqueeze x=u
      · rw [if_pos hX,if_neg (by omega),if_pos hX]
      · rw [if_neg hX]
        by_cases hY:unsqueeze x=u+z
        · rw [if_pos hY,if_pos hY]
        · rw [if_neg hY,if_neg hY,if_neg hX]
          simp [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]
    · have hGate:bulkGate z u η=false:=by
        by_contra! h
        have h':bulkGate z u η=true:=by cases E:bulkGate z u η<;>simp_all
        obtain ⟨h1,h2,h3,h4⟩:=bulkGate_true z u η h'
        exact hg ⟨by simpa [palmOccupation,h1] using h3,by simpa [palmOccupation,h2] using h4⟩
      ext x
      simp [bulkUpdate,orderArrowUpdate,hGate,hg]
#print axioms nearestTagRank_zero
#print axioms nearestOrderArrowShift
#print axioms nearestMarkedOrderArrow_agreement
end
end ASEP1D
