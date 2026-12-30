import ASEP1DPalmPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def intTranslate (d:ℤ):ℤ≃ℤ:=⟨fun x=>d+x,fun x=>x-d,by intro x;change d+x-d=x;omega,by intro x;change d+(x-d)=x;omega⟩
def orderArrowLabPerm (u z d:ℤ):ℤ≃ℤ:=
  (intTranslate d).trans ((Equiv.swap ((Equiv.swap u (u+z)) 0) d).trans (Equiv.swap u (u+z)))
theorem orderArrowLabPerm_zero (u z d:ℤ):orderArrowLabPerm u z d 0=0:=by
  unfold orderArrowLabPerm
  change Equiv.swap u (u+z) (Equiv.swap ((Equiv.swap u (u+z)) 0) d (d+0))=0
  rw [add_zero,Equiv.swap_apply_right]
  exact Equiv.swap_apply_self _ _ _
def squeezedPerm (e:ℤ≃ℤ) (h0:e 0=0):ℤ≃ℤ where
  toFun:=fun x=>squeeze (e (unsqueeze x))
  invFun:=fun x=>squeeze (e.symm (unsqueeze x))
  left_inv:=by
    intro x
    have hne:e (unsqueeze x)≠0:=by intro H;apply unsqueeze_nonzero x;apply e.injective;rw [H,h0]
    dsimp only
    rw [unsqueeze_squeeze _ hne,e.symm_apply_apply,squeeze_unsqueeze]
  right_inv:=by
    intro x
    have hne:e.symm (unsqueeze x)≠0:=by intro H;apply unsqueeze_nonzero x;rw [←e.apply_symm_apply (unsqueeze x),H,h0]
    dsimp only
    rw [unsqueeze_squeeze _ hne,e.apply_symm_apply,squeeze_unsqueeze]
def orderArrowBranchPerm (u z d:ℤ):ℤ≃ℤ:=squeezedPerm (orderArrowLabPerm u z d) (orderArrowLabPerm_zero u z d)
theorem ordinaryJump_swap (ζ:ℤ→Bool) (u v:ℤ) (hu:ζ u=true) (hv:ζ v=false):
    ordinaryJump ζ u v=ζ∘Equiv.swap u v:=by
  have hne:u≠v:=by intro h;rw [h, hv] at hu;contradiction
  funext x
  unfold ordinaryJump
  change (if x=v then true else if x=u then false else ζ x)=ζ (Equiv.swap u v x)
  by_cases hx:x=v
  · subst x;rw [if_pos rfl,Equiv.swap_apply_right,hu]
  · by_cases hx':x=u
    · subst x;rw [if_neg hne,if_pos rfl,Equiv.swap_apply_left,hv]
    · rw [if_neg hx,if_neg hx',Equiv.swap_apply_of_ne_of_ne hx' hx]
theorem swap_equalOccupancy (ζ:ℤ→Bool) (u v:ℤ) (h:ζ u=ζ v) (x:ℤ):
    ζ (Equiv.swap u v x)=ζ x:=by
  by_cases hx:x=u
  · subst x;rw [Equiv.swap_apply_left,h]
  · by_cases hy:x=v
    · subst x;rw [Equiv.swap_apply_right,h]
    · rw [Equiv.swap_apply_of_ne_of_ne hx hy]
theorem orderArrowBranch_perm_exact (η:ℤ→Bool) (u z:ℤ) (h:labTwoSided η)
    (hu:palmOccupation η u=true) (hv:palmOccupation η (u+z)=false):
    orderArrowUpdate η u z=η∘orderArrowBranchPerm u z (orderArrowShift (palmOccupation η) u z):=by
  let ζ:=palmOccupation η
  let d:=orderArrowShift ζ u z
  let ξ:=ordinaryJump ζ u (u+z)
  let r:=Equiv.swap u (u+z) 0
  have H:=orderArrowShift_spec ζ u z (palmOccupation_twoSided η h) (by simp [ζ,palmOccupation]) hu hv
  have hc:ξ d=true:=H.1
  have hswap:=ordinaryJump_swap ζ u (u+z) hu hv
  have hr:ξ r=true:=by
    unfold ξ
    rw [hswap]
    change ζ (Equiv.swap u (u+z) (Equiv.swap u (u+z) 0))=true
    rw [Equiv.swap_apply_self];simp [ζ,palmOccupation]
  have hEq:ξ r=ξ d:=hr.trans hc.symm
  funext x
  unfold orderArrowUpdate
  rw [if_pos ⟨hu,hv⟩]
  change ξ (d+unsqueeze x)=η (squeeze (orderArrowLabPerm u z d (unsqueeze x)))
  have hne:orderArrowLabPerm u z d (unsqueeze x)≠0:=by
    intro H0;apply unsqueeze_nonzero x;apply (orderArrowLabPerm u z d).injective
    rw [H0,orderArrowLabPerm_zero]
  have hP:η (squeeze (orderArrowLabPerm u z d (unsqueeze x)))=ζ (orderArrowLabPerm u z d (unsqueeze x)):=by
    unfold ζ palmOccupation;rw [if_neg hne]
  rw [hP]
  change ξ (d+unsqueeze x)=ζ (Equiv.swap u (u+z) (Equiv.swap r d (d+unsqueeze x)))
  have he:ξ (Equiv.swap r d (d+unsqueeze x))=ξ (d+unsqueeze x):=swap_equalOccupancy ξ r d hEq _
  rw [show ζ (Equiv.swap u (u+z) (Equiv.swap r d (d+unsqueeze x)))=ξ (Equiv.swap r d (d+unsqueeze x)) from by unfold ξ;rw [hswap];rfl]
  exact he.symm
#print axioms orderArrowLabPerm_zero
#print axioms ordinaryJump_swap
#print axioms swap_equalOccupancy
#print axioms orderArrowBranch_perm_exact
end
end ASEP1D
