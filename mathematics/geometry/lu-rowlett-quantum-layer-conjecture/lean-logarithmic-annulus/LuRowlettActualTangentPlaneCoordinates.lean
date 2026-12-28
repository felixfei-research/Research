import LuRowlettActualCriticalScaleEscape
open Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

/-- In the actual real three-dimensional ambient vector space, the orthogonal
projection onto a unit normal's tangent plane has complex plane coordinates.
The isometric inclusion and coordinate projection are constructed. -/
theorem dimensionThreeTangentPlaneCoordinates {E:Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim:Module.finrank ℝ E=3) (n:E) (hn:‖n‖=1):
    ∃ (I:ℂ→ₗᵢ[ℝ]E) (pr:E→L[ℝ]ℂ),∀ w,I (pr w)=normalProjectionCLM n w:=by
  have hn0:n≠0:=by intro he;rw [he,norm_zero] at hn;norm_num at hn
  letI:Fact (Module.finrank ℝ E=2+1):=⟨hdim⟩
  let W:Submodule ℝ E:=(Submodule.span ℝ {n})ᗮ
  let B:OrthonormalBasis (Fin 2) ℝ W:=OrthonormalBasis.fromOrthogonalSpanSingleton 2 hn0
  let e:ℂ≃ₗᵢ[ℝ]W:=Complex.orthonormalBasisOneI.repr.trans B.repr.symm
  have hW:∀ w,normalProjectionCLM n w∈W:=by
    intro w
    apply (Submodule.mem_orthogonal _ _).2
    intro u hu
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hu
    rw [←ha,real_inner_smul_left,normalProjectionCLM_apply,normalOrthogonalProjection,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one,real_inner_comm n w,sub_self,mul_zero]
  let I:=W.subtypeₗᵢ.comp e.toLinearIsometry
  let pr:=e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((normalProjectionCLM n).codRestrict W hW)
  refine ⟨I,pr,?_⟩
  intro w
  change ((e (e.symm ⟨normalProjectionCLM n w,hW w⟩):W):E)=_
  rw [e.apply_symm_apply]

#print axioms dimensionThreeTangentPlaneCoordinates
end
end LuRowlettLogPotential
