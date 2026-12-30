import ASEP1DOrderArrowPositionLocal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderPosition_localAgreement (η θ:ℤ→Bool) (hη:labTwoSided η) (hθ:labTwoSided θ) (j:ℤ)
    (h:∀x,min 0 (orderPosition η j) ≤ x → x ≤ max 0 (orderPosition η j) → palmOccupation η x=palmOccupation θ x):
    orderPosition θ j=orderPosition η j:=by
  let X:=orderPosition η j
  have hX:palmOccupation θ X=true:=by
    rw [←h X (min_le_right _ _) (le_max_right _ _)]
    exact orderPosition_occupied η hη.1 hη.2 j
  have hc:orderedIntervalCount (palmOccupation θ) 0 X=j:=by
    rw [←orderPosition_count η hη.1 hη.2 j]
    unfold orderedIntervalCount
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hl,hr⟩:=Finset.mem_Ioc.mp hx
    rw [occupationInt,←h x hl.le hr]
    rfl
  obtain ⟨x,hx,hu⟩:=rootedLabel_unique (palmOccupation θ) 0 (by simp [palmOccupation]) (palmOccupation_twoSided θ hθ) j
  exact (hu _ ⟨orderPosition_occupied θ hθ.1 hθ.2 j,orderPosition_count θ hθ.1 hθ.2 j⟩).trans (hu X ⟨hX,hc⟩).symm
theorem gapSequence_localAgreement (η θ:ℤ→Bool) (hη:labTwoSided η) (hθ:labTwoSided θ) (j N:ℤ)
    (h0:0≤N) (h1:|orderPosition η j|≤N) (h2:|orderPosition η (j+1)|≤N)
    (h:∀x,|x|≤N→palmOccupation η x=palmOccupation θ x):
    gapSequence θ j=gapSequence η j:=by
  have H(i:ℤ)(hi:|orderPosition η i|≤N):orderPosition θ i=orderPosition η i:=by
    apply orderPosition_localAgreement η θ hη hθ i
    intro x hx hx'
    apply h
    rw [abs_le] at hi ⊢
    constructor
    · exact (le_min (by omega) hi.1).trans hx
    · exact hx'.trans (max_le (by omega) hi.2)
  have E1:=H j h1
  have E2:=H (j+1) h2
  have Y1:=orderPosition_step η j
  have Y2:=orderPosition_step θ j
  omega
#print axioms orderPosition_localAgreement
#print axioms gapSequence_localAgreement
end
end ASEP1D
