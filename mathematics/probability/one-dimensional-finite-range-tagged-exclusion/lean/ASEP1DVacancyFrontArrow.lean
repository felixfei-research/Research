import ASEP1DVacancyFrontClamp
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def solidNeighborhood (Q:ℕ) (η:ℤ→Bool):Prop:=∀x:ℤ,|x|≤(Q:ℤ)→palmOccupation η x=true
theorem solidArrow_noRootShift (η:ℤ→Bool) (u z:ℤ) (Q:ℕ) (hZ:|z|≤(Q:ℤ)) (hSolid:solidNeighborhood Q η)
    (hv:palmOccupation η (u+z)=false):0<min u (u+z)∨max u (u+z)<0:=by
  by_contra! H
  have he:|u+z|≤|z|:=by
    rcases le_total u (u+z) with h|h
    · rw [min_eq_left h,max_eq_right h] at H
      rw [abs_of_nonneg H.2,abs_of_nonneg (by omega:z≥0)]
      omega
    · rw [min_eq_right h,max_eq_left h] at H
      rw [abs_of_nonpos H.1,abs_of_nonpos (by omega:z≤0)]
      omega
  have H':=hSolid (u+z) (he.trans hZ)
  rw [hv] at H'
  contradiction
theorem solidArrow_palmUpdate (η:ℤ→Bool) (u z:ℤ) (Q:ℕ) (hZ:|z|≤(Q:ℤ)) (hSolid:solidNeighborhood Q η)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false) (x:ℤ):
    palmOccupation (orderArrowUpdate η u z) x=ordinaryJump (palmOccupation η) u (u+z) x:=by
  have hOut:=solidArrow_noRootShift η u z Q hZ hSolid hv
  unfold orderArrowUpdate
  rw [if_pos ⟨hu,hv⟩]
  unfold orderArrowShift
  rw [if_pos hOut]
  by_cases hx:x=0
  · subst x
    have h1:u≠0:=by omega
    have h2:u+z≠0:=by omega
    simp [ordinaryJump,palmOccupation,h1.symm,h2.symm]
  · rw [palmOccupation,if_neg hx,unsqueeze_squeeze x hx,zero_add]
theorem vacancyFront_solidLower (R Q:ℕ) (hQR:Q≤R) (η:ℤ→Bool) (hSolid:solidNeighborhood Q η):
    Q≤vacancyFrontNat R η:=by
  by_contra! H
  have hv:=vacancyFrontNat_spec R η (H.trans_le hQR)
  have h:=hSolid ((vacancyFrontNat R η:ℤ)+1) (by rw [abs_of_nonneg (by positivity)];omega)
  rw [hv] at h
  contradiction
theorem vacancyFront_arrow_le (R Q:ℕ) (hQR:Q≤R) (η:ℤ→Bool) (hSolid:solidNeighborhood Q η) (u z:ℤ) (hz:z≠0)
    (hZ:|z|≤(Q:ℤ)) (hN:vacancyFrontNat R η<R):
    (vacancyFrontNat R (orderArrowUpdate η u z):ℤ)-(vacancyFrontNat R η:ℤ)≤
      if u+z=(vacancyFrontNat R η:ℤ)+1 then -z else 0:=by
  let r:ℤ:=(vacancyFrontNat R η:ℤ)+1
  have hr:0<r:=by unfold r;positivity
  have hQ:=vacancyFront_solidLower R Q hQR η hSolid
  have hrv:palmOccupation η r=false:=vacancyFrontNat_spec R η hN
  by_cases hG:palmOccupation η u=true∧palmOccupation η (u+z)=false
  · have huu:u≠r:=by intro h;rw [h,hrv] at hG;exact Bool.false_ne_true hG.1
    by_cases hD:u+z=r
    · have hu0:0<u:=by unfold r at hD;rw [abs_le] at hZ;omega
      have hv':palmOccupation (orderArrowUpdate η u z) u=false:=by
        rw [solidArrow_palmUpdate η u z Q hZ hSolid hG.1 hG.2]
        simp [ordinaryJump,hz]
      have H:=vacancyFrontNat_le_of_vacant R (orderArrowUpdate η u z) u hu0 hv'
      rw [if_pos hD]
      unfold r at hD
      omega
    · have hv':palmOccupation (orderArrowUpdate η u z) r=false:=by
        rw [solidArrow_palmUpdate η u z Q hZ hSolid hG.1 hG.2]
        simp [ordinaryJump,Ne.symm hD,huu.symm,hrv]
      have H:=vacancyFrontNat_le_of_vacant R (orderArrowUpdate η u z) r hr hv'
      rw [if_neg hD]
      unfold r at H
      omega
  · rw [show orderArrowUpdate η u z=η by unfold orderArrowUpdate;rw [if_neg hG],sub_self]
    by_cases hD:u+z=r
    · rw [if_pos hD]
      by_contra! h
      have hu0:0<u:=by unfold r at hD;rw [abs_le] at hZ;omega
      have huN:u≤(vacancyFrontNat R η:ℤ):=by unfold r at hD;omega
      have hu:=vacancyFrontNat_occupied R η u hu0 huN
      exact hG ⟨hu,hD ▸ hrv⟩
    · rw [if_neg hD]
#print axioms solidArrow_noRootShift
#print axioms solidArrow_palmUpdate
#print axioms vacancyFront_solidLower
#print axioms vacancyFront_arrow_le
end
end ASEP1D
