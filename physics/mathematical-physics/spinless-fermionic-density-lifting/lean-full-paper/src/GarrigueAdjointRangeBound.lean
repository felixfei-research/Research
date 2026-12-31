import GarrigueEnsembleBasisTail

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem adjoint_range_of_dual_bound (J:V→L[ℂ] H) (c:H) (C:ℝ)
    (hC:0≤C) (h:∀ x:H,‖⟪c,x⟫_ℂ‖≤C*‖J.adjoint x‖) :
    ∃ v:V,J v=c ∧ ‖v‖≤C := by
  let M := LinearMap.range J.adjoint.toLinearMap
  let pre (x:M) : H := Classical.choose x.property
  have hpre (x:M) : J.adjoint (pre x)=x.val := Classical.choose_spec x.property
  have hsame (x y:H) (he:J.adjoint x=J.adjoint y) : ⟪c,x⟫_ℂ=⟪c,y⟫_ℂ := by
    have hb:=h (x-y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero,inner_sub_right] at hb
    have hz:=norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    exact sub_eq_zero.mp hz
  let F : M→ₗ[ℂ] ℂ := {
    toFun:=fun x=>⟪c,pre x⟫_ℂ
    map_add':=by
      intro x y
      rw [←inner_add_right]
      apply hsame
      rw [map_add,hpre,hpre,hpre]
      rfl
    map_smul':=by
      intro a x
      rw [RingHom.id_apply,smul_eq_mul,←inner_smul_right]
      apply hsame
      rw [map_smul,hpre,hpre]
      rfl }
  have hF (x:M) : ‖F x‖≤C*‖x‖ := by
    change ‖⟪c,pre x⟫_ℂ‖≤C*‖x.val‖
    exact (h (pre x)).trans_eq (by rw [hpre])
  let F' := F.mkContinuous C hF
  obtain ⟨G,hG,hGn⟩:=exists_extension_norm_eq M F'
  let v := (InnerProductSpace.toDual ℂ V).symm G
  have hvn : ‖v‖≤C := by
    change ‖(InnerProductSpace.toDual ℂ V).symm G‖≤C
    rw [LinearIsometryEquiv.norm_map,hGn]
    exact LinearMap.mkContinuous_norm_le _ hC hF
  refine ⟨v,?_,hvn⟩
  apply ext_inner_right ℂ
  intro x
  let y:M := ⟨J.adjoint x,⟨x,rfl⟩⟩
  calc
    ⟪J v,x⟫_ℂ=⟪v,J.adjoint x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right J v x).symm
    _=G y.val := InnerProductSpace.toDual_symm_apply
    _=F' y := hG y
    _=⟪c,x⟫_ℂ := hsame (pre y) x (hpre y)

#print axioms adjoint_range_of_dual_bound
end GarrigueFull
