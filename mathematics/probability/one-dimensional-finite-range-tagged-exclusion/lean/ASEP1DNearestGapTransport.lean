import ASEP1DOrderArrowDestinationLabel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem nearestOrderRightVacant (η:ℤ→Bool) (hη:labTwoSided η) (i:ℤ) (h:0<gapSequence η i):
    palmOccupation η (orderPosition η i+1)=false:=by
  have E:=orderPosition_step η i
  exact orderPosition_between_vacant η hη.1 hη.2 i _ (by omega) (by omega)
theorem nearestOrderLeftVacant (η:ℤ→Bool) (hη:labTwoSided η) (i:ℤ) (h:0<gapSequence η (i-1)):
    palmOccupation η (orderPosition η i-1)=false:=by
  have E:=orderPosition_step η (i-1)
  rw [show i-1+1=i by omega] at E
  apply orderPosition_between_vacant η hη.1 hη.2 (i-1)
  · omega
  · rw [show i-1+1=i by omega];omega
theorem nearestOrderPositions_update (η:ℤ→Bool) (hη:labTwoSided η) (i z:ℤ) (hz:|z|=1)
    (hv:palmOccupation η (orderPosition η i+z)=false) (j:ℤ):
    orderArrowShift (palmOccupation η) (orderPosition η i) z+
      orderPosition (orderArrowUpdate η (orderPosition η i) z) j=orderPosition η j+(if j=i then z else 0):=by
  let u:=orderPosition η i
  have hu:palmOccupation η u=true:=orderPosition_occupied η hη.1 hη.2 i
  by_cases h:j=i
  · subst j
    rw [if_pos rfl]
    exact orderArrowUpdate_label_at η hη u z (u+z) i hu hv (ordinaryJump_destination _ _ _) (nearestOrderDestinationLabel η hη i z hz hv)
  · rw [if_neg h,add_zero]
    have h1:orderPosition η j≠u:=fun H=>h ((orderPosition_strictMono η).injective H)
    have h2:orderPosition η j≠u+z:=by
      intro H;rw [←H] at hv
      have he:=orderPosition_occupied η hη.1 hη.2 j
      rw [he] at hv;contradiction
    have h3:=nearestAbs_one z hz
    have hOut:orderPosition η j<min u (u+z)∨max u (u+z)<orderPosition η j:=by
      rcases h3 with rfl|rfl<;>omega
    exact orderArrowUpdate_position_outside η hη u z j hu hv hOut
theorem nearestGapTransport (η:ℤ→Bool) (hη:labTwoSided η) (i z:ℤ) (hz:|z|=1)
    (hv:palmOccupation η (orderPosition η i+z)=false) (j:ℤ):
    (gapSequence (markedArrowUpdate (orderPosition η i) z η) j:ℤ)=
      (gapSequence η j:ℤ)+(if j+1=i then z else 0)-(if j=i then z else 0):=by
  have H1:=nearestOrderPositions_update η hη i z hz hv j
  have H2:=nearestOrderPositions_update η hη i z hz hv (j+1)
  rw [nearestMarkedOrderArrow_agreement η hη (orderPosition η i) z hz]
  have H:=orderPosition_step (orderArrowUpdate η (orderPosition η i) z) j
  have H0:=orderPosition_step η j
  omega
#print axioms nearestOrderRightVacant
#print axioms nearestOrderLeftVacant
#print axioms nearestOrderPositions_update
#print axioms nearestGapTransport
end
end ASEP1D
