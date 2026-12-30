import ASEP1DCentralGapLargeArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem centralGap_negativeArrow_bound (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ)
    (hz:z<0) (hN:-z≤(gapSequence η 0:ℤ)):
    (gapSequence (orderArrowUpdate η u z) 0:ℤ)-(gapSequence η 0:ℤ)≤
      (if u=orderPosition η 1 then z else 0)-(if u=0 then z else 0):=by
  let b:=orderPosition η 1
  let γ:=orderReroot η 1
  let ζ:=palmOccupation η
  have hb:b=(gapSequence η 0:ℤ)+1:=by have H:=orderPosition_step η 0;simpa [b,orderPosition_zero] using H
  have hb0:0<b:=by omega
  have hR:palmOccupation γ=fun x=>ζ (b+x):=funext fun x=>orderReroot_palm η 1 hη.1 hη.2 x
  have hgI:labTwoSided γ:=⟨orderReroot_unboundedRight η 1 hη.1 hη.2,orderReroot_unboundedLeft η 1 hη.1 hη.2⟩
  have h0:palmOccupation γ 0=true:=by simp [palmOccupation]
  have hbOcc:ζ b=true:=orderPosition_occupied η hη.1 hη.2 1
  have hVac:∀x,0<x→x<b→ζ x=false:=fun x h1 h2=>centralGap_arrow_large_vacancy η hη x h1 (by omega)
  change _≤(if u=b then z else 0)-(if u=0 then z else 0)
  by_cases hGate:ζ u=true∧ζ (u+z)=false
  · have hGate':palmOccupation γ (u-b)=true∧palmOccupation γ (u-b+z)=false:=by rw [hR];simpa only [show b+(u-b)=u by ring,show b+(u-b+z)=u+z by ring] using hGate
    rw [centralGap_arrow_delta η hη u z hGate]
    change orderArrowShift (palmOccupation γ) (u-b) z-orderArrowShift ζ u z≤_
    have h1:orderArrowShift (palmOccupation γ) (u-b) z≤0:=orderArrowShift_nonpos _ _ z hz (palmOccupation_twoSided γ hgI) h0 hGate'.1 hGate'.2
    have h2:z≤orderArrowShift ζ u z:=by
      have H:=orderArrowShift_bound ζ u z
      rw [abs_of_neg hz,abs_le] at H
      omega
    have h3:u≠0→ orderArrowShift ζ u z=0:=by
      intro hu
      by_contra! H
      have HC:=orderArrowShift_nonzero_crosses ζ u z H
      have huB:0<u∧u<b:=by omega
      have hv:=hVac u huB.1 huB.2
      exact Bool.noConfusion (hGate.1.symm.trans hv)
    have h4:u=b→ orderArrowShift (palmOccupation γ) (u-b) z=z:=by
      intro hu
      rw [hu,sub_self]
      apply orderArrowShift_clearLeft _ z hz (palmOccupation_twoSided γ hgI) h0
      intro x h1 h2
      rw [hR]
      exact hVac (b+x) (by omega) (by omega)
    split_ifs <;> omega
  · have e:orderArrowUpdate η u z=η:=if_neg hGate
    rw [e,sub_self]
    have hu:u≠b:=by intro hu;apply hGate;rw [hu];exact ⟨hbOcc,hVac (b+z) (by omega) (by omega)⟩
    rw [if_neg hu]
    split_ifs <;> omega
#print axioms centralGap_negativeArrow_bound
end
end ASEP1D
