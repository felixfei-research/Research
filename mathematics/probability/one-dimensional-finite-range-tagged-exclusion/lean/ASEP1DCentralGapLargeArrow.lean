import ASEP1DOrderArrowShiftClear
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem orderArrowShift_nonzero_crosses (ζ:ℤ→Bool) (u z:ℤ) (h:orderArrowShift ζ u z≠0):
    min u (u+z)≤0∧0≤max u (u+z):=by
  by_contra! H
  unfold orderArrowShift at h
  rw [if_pos (by omega:0<min u (u+z)∨max u (u+z)<0)] at h
  exact h rfl
theorem centralGap_positiveArrow_bound (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ)
    (hz:0<z) (hN:z≤(gapSequence η 0:ℤ)):
    (gapSequence (orderArrowUpdate η u z) 0:ℤ)-(gapSequence η 0:ℤ)≤
      (if u=orderPosition η 1 then z else 0)-(if u=0 then z else 0):=by
  let b:=orderPosition η 1
  let γ:=orderReroot η 1
  let ζ:=palmOccupation η
  have hb:b=(gapSequence η 0:ℤ)+1:=by have H:=orderPosition_step η 0;simpa [b,orderPosition_zero] using H
  have hb0:0<b:=by omega
  have hR:palmOccupation γ=fun x=>ζ (b+x):=funext fun x=>orderReroot_palm η 1 hη.1 hη.2 x
  have hgI:labTwoSided γ:=⟨orderReroot_unboundedRight η 1 hη.1 hη.2,orderReroot_unboundedLeft η 1 hη.1 hη.2⟩
  have h0:ζ 0=true:=by simp [ζ,palmOccupation]
  have hVac:∀x,0<x→x<b→ζ x=false:=fun x h1 h2=>centralGap_arrow_large_vacancy η hη x h1 (by omega)
  change _≤(if u=b then z else 0)-(if u=0 then z else 0)
  by_cases hGate:ζ u=true∧ζ (u+z)=false
  · have hGate':palmOccupation γ (u-b)=true∧palmOccupation γ (u-b+z)=false:=by rw [hR];simpa only [show b+(u-b)=u by ring,show b+(u-b+z)=u+z by ring] using hGate
    rw [centralGap_arrow_delta η hη u z hGate]
    change orderArrowShift (palmOccupation γ) (u-b) z-orderArrowShift ζ u z≤_
    have h1:0≤orderArrowShift ζ u z:=orderArrowShift_nonneg ζ u z hz (palmOccupation_twoSided η hη) h0 hGate.1 hGate.2
    have h2:orderArrowShift (palmOccupation γ) (u-b) z≤z:=by
      have H:=orderArrowShift_bound (palmOccupation γ) (u-b) z
      rw [abs_of_pos hz,abs_le] at H
      exact H.2
    have h3:u≠b→ orderArrowShift (palmOccupation γ) (u-b) z=0:=by
      intro hu
      by_contra! H
      have HC:=orderArrowShift_nonzero_crosses (palmOccupation γ) (u-b) z H
      have huB:0<u∧u<b:=by omega
      have hv:=hVac u huB.1 huB.2
      exact Bool.noConfusion (hGate.1.symm.trans hv)
    have h4:u=0→ orderArrowShift ζ u z=z:=by
      intro hu
      rw [hu]
      exact orderArrowShift_clearRight ζ z hz (palmOccupation_twoSided η hη) h0 (fun x h1 h2=>hVac x h1 (by omega))
    split_ifs with hb' hu <;> try omega
  · have e:orderArrowUpdate η u z=η:=if_neg hGate
    rw [e,sub_self]
    have hu:u≠0:=by intro hu;apply hGate;rw [hu,zero_add];exact ⟨h0,hVac z hz (by omega)⟩
    rw [if_neg hu,sub_zero]
    split_ifs <;> omega
#print axioms orderArrowShift_nonzero_crosses
#print axioms centralGap_positiveArrow_bound
end
end ASEP1D
