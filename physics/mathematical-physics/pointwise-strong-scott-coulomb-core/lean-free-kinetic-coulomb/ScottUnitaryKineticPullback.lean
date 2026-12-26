import ScottPositiveMultiplication

namespace ScottKinetic
noncomputable section
open Filter Set
open scoped InnerProductSpace Topology LinearPMap
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def kineticPullback (U:H≃ₗᵢ[ℂ] K)(A:K→ₗ.[ℂ] K):H→ₗ.[ℂ] H where
  domain:=A.domain.comap U.toLinearEquiv.toLinearMap
  toFun:=U.symm.toLinearEquiv.toLinearMap.comp
    (A.toFun.comp (LinearMap.codRestrict A.domain
      (U.toLinearEquiv.toLinearMap.comp (A.domain.comap U.toLinearEquiv.toLinearMap).subtype) (fun u=>u.prop)))

theorem kinetic_pullback_positive (U:H≃ₗᵢ[ℂ] K)(A:K→ₗ.[ℂ] K)
    (hpos:∀ u:A.domain,0≤(⟪(u:K),A u⟫_ℂ).re) (u:(kineticPullback U A).domain):
    0≤(⟪(u:H),kineticPullback U A u⟫_ℂ).re:=by
  rw [←U.inner_map_map]
  change 0≤(⟪U (u:H),U (U.symm (A ⟨U (u:H),u.prop⟩))⟫_ℂ).re
  rw [U.apply_symm_apply]
  exact hpos ⟨U (u:H),u.prop⟩

theorem kinetic_pullback_selfadjoint (U:H≃ₗᵢ[ℂ] K)(A:K→ₗ.[ℂ] K)
    (hA:IsSelfAdjoint A)(hpos:∀ u:A.domain,0≤(⟪(u:K),A u⟫_ℂ).re):
    IsSelfAdjoint (kineticPullback U A):=by
  let B:=kineticPullback U A
  have hD:Dense (B.domain:Set H):=by
    change Dense (U ⁻¹' (A.domain:Set K))
    exact U.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr hA.dense_domain
  have hAs:A.IsFormalAdjoint A:=by
    have h:=LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hB:B.IsFormalAdjoint B:=by
    intro u v
    rw [←U.inner_map_map,←U.inner_map_map]
    change ⟪U (U.symm (A ⟨U (u:H),u.prop⟩)),U (v:H)⟫_ℂ=
      ⟪U (u:H),U (U.symm (A ⟨U (v:H),v.prop⟩))⟫_ℂ
    rw [U.apply_symm_apply,U.apply_symm_apply]
    exact hAs ⟨U (u:H),u.prop⟩ ⟨U (v:H),v.prop⟩
  have hs:Function.Surjective (ScottFourier.spectatorShift B 1):=by
    intro y
    obtain ⟨v,hv⟩:=ScottFourier.spectator_shift_surjective A hA hpos zero_lt_one (U y)
    let u:B.domain:=⟨U.symm (v:K),by change U (U.symm (v:K))∈A.domain;simpa using v.prop⟩
    refine ⟨u, U.injective ?_⟩
    rw [ScottFourier.spectator_shift_apply,map_add,map_smul]
    change U (U.symm (v:K))+(1:ℂ) • U (U.symm (A ⟨U (U.symm (v:K)),u.prop⟩))=U y
    have he:(⟨U (U.symm (v:K)),u.prop⟩:A.domain)=v:=Subtype.ext (U.apply_symm_apply _)
    rw [he,U.apply_symm_apply,U.apply_symm_apply]
    rw [ScottFourier.spectator_shift_apply] at hv
    exact hv
  exact ScottFourier.symmetric_surjective_shift_selfadjoint B hD hB zero_lt_one hs

end
end ScottKinetic
#print axioms ScottKinetic.kinetic_pullback_positive
#print axioms ScottKinetic.kinetic_pullback_selfadjoint
