import ASEP1DPhysicalRankPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalLabelRank_fixedOutside (η:ℤ→Bool) (u z j:ℤ)
    (h:orderPosition η j<min u (u+z)∨max u (u+z)<orderPosition η j):
    physicalLabelRank η u z j=j:=by
  unfold physicalLabelRank ordinaryRankIncrement jumpCurrent leftIndicator
  have H:orderPosition η j≠u:=by omega
  rw [if_neg H]
  rcases h with h|h
  · rw [if_neg (by omega:¬u≤orderPosition η j),if_neg (by omega:¬u+z≤orderPosition η j)]
    ring
  · rw [if_pos (by omega:u≤orderPosition η j),if_pos (by omega:u+z≤orderPosition η j)]
    ring
theorem physicalLabelRank_fixedFar (η:ℤ→Bool) (u z j:ℤ) (h:|u|+|z| < |j|):
    physicalLabelRank η u z j=j:=by
  apply physicalLabelRank_fixedOutside
  have H:=orderPosition_rankBounds η j
  have hu:=abs_le.mp (le_refl |u|)
  have hz:=abs_le.mp (le_refl |z|)
  by_cases hj:0≤j
  · rw [abs_of_nonneg hj] at h
    right
    have H1:=H.1 hj
    omega
  · rw [abs_of_nonpos (by omega:j≤0)] at h
    left
    have H2:=H.2 (by omega:j≤0)
    omega
theorem physicalLabelRank_reroot (η:ℤ→Bool) (hη:labTwoSided η) (u z j k:ℤ):
    physicalLabelRank (orderReroot η k) (u-orderPosition η k) z j=physicalLabelRank η u z (k+j)-k:=by
  let X:=orderPosition η k
  let Y:=orderPosition η (k+j)
  have hP:palmOccupation (orderReroot η k)=fun x=>palmOccupation η (X+x):=funext fun x=>orderReroot_palm η k hη.1 hη.2 x
  unfold physicalLabelRank
  rw [orderPosition_reroot η k j hη.1 hη.2]
  change j+ordinaryRankIncrement (palmOccupation (orderReroot η k)) (Y-X) (u-X) z=k+j+ordinaryRankIncrement (palmOccupation η) Y u z-k
  have H:ordinaryRankIncrement (palmOccupation (orderReroot η k)) (Y-X) (u-X) z=ordinaryRankIncrement (palmOccupation η) Y u z:=by
    unfold ordinaryRankIncrement
    by_cases he:Y=u
    · rw [if_pos (by omega:Y-X=u-X),if_pos he,hP]
      have H1:=strictBetweenCount_translate (-X) u (u+z) (palmOccupation η)
      rw [show -X+u=u-X by omega,show -X+(u+z)=u-X+z by omega] at H1
      have heq:(fun x=>palmOccupation η (x- -X))=(fun x=>palmOccupation η (X+x)):=by ext x;congr 1;omega
      rw [heq] at H1
      rw [H1]
    · rw [if_neg (by omega:Y-X≠u-X),if_neg he]
      have H1:=jumpCurrent_translate X (Y-X) (u-X) (u-X+z)
      rw [show X+(Y-X)=Y by omega,show X+(u-X)=u by omega,show X+(u-X+z)=u+z by omega] at H1
      rw [←H1]
  rw [H]
  ring
#print axioms physicalLabelRank_fixedOutside
#print axioms physicalLabelRank_fixedFar
#print axioms physicalLabelRank_reroot
end
end ASEP1D
