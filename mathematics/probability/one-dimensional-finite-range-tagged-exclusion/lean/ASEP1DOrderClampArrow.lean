import ASEP1DOrderArrowLocalAgreement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderArrowShift_farZero (ζ:ℤ→Bool) (u z:ℤ) (h:|z| < |u|):
    orderArrowShift ζ u z=0:=by
  unfold orderArrowShift
  rw [if_pos]
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu] at h
    have hz:=abs_le.mp (le_refl |z|)
    left;rw [lt_min_iff];omega
  · rw [abs_of_nonpos hu] at h
    have hz:=abs_le.mp (le_refl |z|)
    right;rw [max_lt_iff];omega
theorem orderClamp_arrow_inside (N:ℤ) (η:ℤ→Bool) (u z:ℤ) (h:|z| < |u|) (hu:|u|≤N) (hv:|u+z|≤N):
    orderClamp N (orderArrowUpdate η u z)=orderArrowUpdate (orderClamp N η) u z:=by
  have e1:=orderClamp_palm N η u hu
  have e2:=orderClamp_palm N η (u+z) hv
  have hgate:(palmOccupation η u=true∧palmOccupation η (u+z)=false)↔(palmOccupation (orderClamp N η) u=true∧palmOccupation (orderClamp N η) (u+z)=false):=by rw [e1,e2]
  unfold orderArrowUpdate
  by_cases hg:palmOccupation η u=true∧palmOccupation η (u+z)=false
  · rw [if_pos hg,if_pos (hgate.mp hg),orderArrowShift_farZero _ u z h,orderArrowShift_farZero _ u z h]
    ext x
    unfold orderClamp
    simp only [zero_add]
    by_cases hx:|unsqueeze x|≤N
    · rw [if_pos hx]
      unfold ordinaryJump
      rw [show (palmOccupation η (unsqueeze x))=palmOccupation (fun x=>if |unsqueeze x|≤N then η x else true) (unsqueeze x) by exact (orderClamp_palm N η _ hx).symm]
    · have hx1:unsqueeze x≠u:=fun he=>hx (he ▸ hu)
      have hx2:unsqueeze x≠u+z:=fun he=>hx (he ▸ hv)
      rw [if_neg hx]
      simp [ordinaryJump,hx1,hx2,palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze,hx]
  · rw [if_neg hg,if_neg (not_congr hgate |>.mp hg)]
theorem orderClamp_arrow_outside (N:ℤ) (η:ℤ→Bool) (u z:ℤ) (h:|z| < |u|) (hu:N < |u|) (hv:N < |u+z|):
    orderClamp N (orderArrowUpdate η u z)=orderClamp N η:=by
  unfold orderArrowUpdate
  split_ifs with hg
  · rw [orderArrowShift_farZero _ u z h]
    ext x
    unfold orderClamp
    simp only [zero_add]
    split_ifs with hx
    · have hx1:unsqueeze x≠u:=by intro E;rw [E] at hx;omega
      have hx2:unsqueeze x≠u+z:=by intro E;rw [E] at hx;omega
      simp [ordinaryJump,hx1,hx2,palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze]
    · rfl
  · rfl
#print axioms orderArrowShift_farZero
#print axioms orderClamp_arrow_inside
#print axioms orderClamp_arrow_outside
end
end ASEP1D
