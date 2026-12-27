import ScottCartesianCoulombSymmetry
import Mathlib.GroupTheory.Perm.Sign

namespace ScottKinetic
noncomputable section
open Filter Set
open scoped InnerProductSpace Topology BigOperators LinearPMap ComplexConjugate
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G:Type*} [Group G] [Fintype G]
variable (U:G→H≃ₗᵢ[ℂ] H)(χ:G→ℂ)
set_option maxHeartbeats 1500000

/-- The closed common character eigenspace of the unitary actions. -/
def characterSector : Submodule ℂ H where
  carrier:={x|∀ g,U g x=χ g • x}
  zero_mem':=by intro g;simp
  add_mem':=by intro x y hx hy g;rw [map_add,hx g,hy g,smul_add]
  smul_mem':=by intro a x hx g;rw [map_smul,hx g,smul_comm]

theorem character_sector_closed : IsClosed (characterSector U χ:Set H):=by
  change IsClosed {x:H|∀ g,U g x=χ g • x}
  rw [show {x:H|∀ g,U g x=χ g • x} = ⋂ g,{x:H|U g x=χ g•x} by ext x;simp]
  exact isClosed_iInter fun g=>isClosed_eq (U g).continuous (continuous_const.smul continuous_id)

def characterAverage : H→L[ℂ] H:=
  (Fintype.card G:ℂ)⁻¹ • ∑ g,χ g • (U g).toContinuousLinearEquiv.toContinuousLinearMap

theorem character_average_apply (x:H):
    characterAverage U χ x=(Fintype.card G:ℂ)⁻¹ • ∑ g,χ g • U g x:=by
  simp [characterAverage,ContinuousLinearMap.sum_apply]

variable (hmul:∀ g h x,U (g*h) x=U g (U h x))
variable (hχmul:∀ g h,χ (g*h)=χ g*χ h)(hχsq:∀ g,χ g*χ g=1)
variable (hχreal:∀ g,conj (χ g)=χ g)

include hmul hχmul hχsq in
theorem character_average_mem (x:H):
    characterAverage U χ x ∈ characterSector U χ:=by
  intro g
  rw [character_average_apply,map_smul,map_sum]
  simp only [map_smul,←hmul]
  have he (h:G):χ h • U (g*h) x=χ g • (χ (g*h) • U (g*h) x):=by
    rw [hχmul,smul_smul,←mul_assoc,hχsq,one_mul]
  simp_rw [he,←Finset.smul_sum]
  rw [smul_comm (Fintype.card G:ℂ)⁻¹ (χ g)]
  congr 2
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _=>rfl)

include hχsq in
theorem character_average_fixes (x:characterSector U χ):
    characterAverage U χ (x:H)=(x:H):=by
  have hn:(Fintype.card G:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [character_average_apply]
  have he (g:G):χ g • U g (x:H)=(x:H):=by rw [x.prop g,smul_smul,hχsq,one_smul]
  simp_rw [he,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hn,one_smul]

include hχreal in
theorem character_average_pair (x:H)(y:characterSector U χ):
    ⟪characterAverage U χ x,(y:H)⟫_ℂ=⟪x,(y:H)⟫_ℂ:=by
  rw [character_average_apply,inner_smul_left,sum_inner]
  rw [Complex.conj_inv,Complex.conj_natCast]
  have he (g:G):⟪χ g • U g x,(y:H)⟫_ℂ=⟪x,(y:H)⟫_ℂ:=by
    rw [inner_smul_left,hχreal]
    have h:⟪U g x,U g (y:H)⟫_ℂ=⟪x,(y:H)⟫_ℂ:=(U g).inner_map_map _ _
    rw [y.prop g,inner_smul_right] at h
    exact h
  simp_rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn:(Fintype.card G:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]

include hmul hχmul hχsq in
theorem character_average_idempotent (x:H):
    characterAverage U χ (characterAverage U χ x)=characterAverage U χ x:=
  character_average_fixes U χ hχsq ⟨_,character_average_mem U χ hmul hχmul hχsq x⟩

include hmul hχmul hχsq hχreal in
theorem character_average_symmetric (x y:H):
    ⟪characterAverage U χ x,y⟫_ℂ=⟪x,characterAverage U χ y⟫_ℂ:=by
  let px:characterSector U χ:=⟨_,character_average_mem U χ hmul hχmul hχsq x⟩
  let py:characterSector U χ:=⟨_,character_average_mem U χ hmul hχmul hχsq y⟩
  calc
    _=⟪(px:H),(py:H)⟫_ℂ:=by
      rw [←inner_conj_symm,←inner_conj_symm (px:H) (py:H),
        character_average_pair U χ hχreal y px]
    _=_:=character_average_pair U χ hχreal x py

end
end ScottKinetic
#print axioms ScottKinetic.character_sector_closed
#print axioms ScottKinetic.character_average_mem
#print axioms ScottKinetic.character_average_fixes
#print axioms ScottKinetic.character_average_pair
#print axioms ScottKinetic.character_average_idempotent
#print axioms ScottKinetic.character_average_symmetric
