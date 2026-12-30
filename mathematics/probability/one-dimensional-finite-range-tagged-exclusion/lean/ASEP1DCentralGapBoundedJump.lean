import ASEP1DCentralGapDrift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem centralGap_jump_bound (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0):
    |centralGapDelta η u z|≤|z|:=by
  let b:=orderPosition η 1
  let γ:=orderReroot η 1
  let ζ:=palmOccupation η
  have hR:palmOccupation γ=fun x=>ζ (b+x):=funext fun x=>orderReroot_palm η 1 hη.1 hη.2 x
  have hgI:labTwoSided γ:=⟨orderReroot_unboundedRight η 1 hη.1 hη.2,orderReroot_unboundedLeft η 1 hη.1 hη.2⟩
  have h0:ζ 0=true:=by simp [ζ,palmOccupation]
  have h0':palmOccupation γ 0=true:=by simp [palmOccupation]
  by_cases hGate:ζ u=true∧ζ (u+z)=false
  · have hGate':palmOccupation γ (u-b)=true∧palmOccupation γ (u-b+z)=false:=by rw [hR];simpa only [show b+(u-b)=u by ring,show b+(u-b+z)=u+z by ring] using hGate
    unfold centralGapDelta
    rw [centralGap_arrow_delta η hη u z hGate]
    change |orderArrowShift (palmOccupation γ) (u-b) z-orderArrowShift ζ u z|≤|z|
    have h1:=orderArrowShift_bound ζ u z
    have h2:=orderArrowShift_bound (palmOccupation γ) (u-b) z
    by_cases hp:0<z
    · have ha:=orderArrowShift_nonneg ζ u z hp (palmOccupation_twoSided η hη) h0 hGate.1 hGate.2
      have hb:=orderArrowShift_nonneg (palmOccupation γ) (u-b) z hp (palmOccupation_twoSided γ hgI) h0' hGate'.1 hGate'.2
      rw [abs_le] at h1 h2 ⊢
      omega
    · have ha:=orderArrowShift_nonpos ζ u z (by omega) (palmOccupation_twoSided η hη) h0 hGate.1 hGate.2
      have hb:=orderArrowShift_nonpos (palmOccupation γ) (u-b) z (by omega) (palmOccupation_twoSided γ hgI) h0' hGate'.1 hGate'.2
      rw [abs_le] at h1 h2 ⊢
      omega
  · have e:orderArrowUpdate η u z=η:=if_neg hGate
    simp [centralGapDelta,e]
#print axioms centralGap_jump_bound
end
end ASEP1D
