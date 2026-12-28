import LuRowlettActualIntrinsicLengthControl
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
open Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section
variable {E Q:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def normalProjectionCLM (n:E):E→L[ℝ]E:=
  ContinuousLinearMap.id ℝ E-(innerSL ℝ n).smulRight n

theorem normalProjectionCLM_apply (n v:E):normalProjectionCLM n v=normalOrthogonalProjection n v:=by
  unfold normalProjectionCLM normalOrthogonalProjection
  simp [real_inner_comm]

theorem tangentProjectedDerivative (A:E→L[ℝ]E) (n n₀:E) (hunit:‖n₀‖=1)
    (htan:∀ q,⟪A q,n⟫_ℝ=0) (hclose:‖n₀-n‖≤1/2):
    ∀ q,‖A q‖≤2*‖normalProjectionCLM n₀ (A q)‖:=by
  intro q
  rw [normalProjectionCLM_apply]
  exact normalControlProjectionLower n n₀ (A q) hunit (htan q) hclose

theorem projectedDifferentialIdentity (A:Q→E) (F:Q→Q) (I:Q→ₗᵢ[ℝ] E)
    (n₀:E) (U:Set Q) (ho:IsOpen U) (q:Q) (hq:q∈U)
    (hA:DifferentiableAt ℝ A q) (hF:DifferentiableAt ℝ F q)
    (hP:∀ z∈U,normalProjectionCLM n₀ (A z)=I (F z)):
    (normalProjectionCLM n₀).comp (fderiv ℝ A q)=I.toContinuousLinearMap.comp (fderiv ℝ F q):=by
  have h1:HasFDerivAt (fun z=>normalProjectionCLM n₀ (A z)) _ q:=
    (normalProjectionCLM n₀).hasFDerivAt.comp q hA.hasFDerivAt
  have h2:HasFDerivAt (fun z=>I (F z)) _ q:=
    I.toContinuousLinearMap.hasFDerivAt.comp q hF.hasFDerivAt
  have he:(fun z=>normalProjectionCLM n₀ (A z))=ᶠ[𝓝 q](fun z=>I (F z)):=
    (show ∀ᶠ z in 𝓝 q,z∈U from ho.mem_nhds hq).mono fun z hz=>hP z hz
  exact h1.unique (h2.congr_of_eventuallyEq he)

theorem projectedChartDerivativeInjective (A:Q→E) (F:Q→Q) (I:Q→ₗᵢ[ℝ] E)
    (n n₀:E) (U:Set Q) (ho:IsOpen U) (q:Q) (hq:q∈U)
    (hA:DifferentiableAt ℝ A q) (hF:DifferentiableAt ℝ F q)
    (hImm:Function.Injective (fderiv ℝ A q))
    (hunit:‖n₀‖=1) (hclose:‖n₀-n‖≤1/2)
    (htan:∀ v,⟪(fderiv ℝ A q) v,n⟫_ℝ=0)
    (hP:∀ z∈U,normalProjectionCLM n₀ (A z)=I (F z)):
    Function.Injective (fderiv ℝ F q):=by
  have hD:=projectedDifferentialIdentity A F I n₀ U ho q hq hA hF hP
  intro u v huv
  have hP0:normalProjectionCLM n₀ ((fderiv ℝ A q) (u-v))=0:=by
    change ((normalProjectionCLM n₀).comp (fderiv ℝ A q)) (u-v)=0
    rw [hD,ContinuousLinearMap.comp_apply,map_sub,huv,sub_self,map_zero]
  have hn:=normalControlProjectionLower n n₀ ((fderiv ℝ A q) (u-v)) hunit (htan _) hclose
  rw [←normalProjectionCLM_apply,hP0,norm_zero,mul_zero] at hn
  have he:(fderiv ℝ A q) (u-v)=0:=norm_le_zero_iff.mp hn
  apply sub_eq_zero.mp
  apply hImm
  simpa only [map_zero] using he

theorem projectedInverseDerivativeBound (G:Q→E) (I:Q→ₗᵢ[ℝ] E) (n n₀:E)
    (U:Set Q) (ho:IsOpen U) (q:Q) (hq:q∈U)
    (hG:DifferentiableAt ℝ G q) (hunit:‖n₀‖=1) (hclose:‖n₀-n‖≤1/2)
    (htan:∀ v,⟪(fderiv ℝ G q) v,n⟫_ℝ=0)
    (hP:∀ z∈U,normalProjectionCLM n₀ (G z)=I z):
    ‖fderiv ℝ G q‖≤2:=by
  have h1:HasFDerivAt (fun z=>normalProjectionCLM n₀ (G z)) _ q:=
    (normalProjectionCLM n₀).hasFDerivAt.comp q hG.hasFDerivAt
  have he:(fun z=>normalProjectionCLM n₀ (G z))=ᶠ[𝓝 q](fun z=>I z):=
    (show ∀ᶠ z in 𝓝 q,z∈U from ho.mem_nhds hq).mono fun z hz=>hP z hz
  have hd:=h1.unique (I.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq he)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hproj:normalProjectionCLM n₀ ((fderiv ℝ G q) v)=I v:=by
    change ((normalProjectionCLM n₀).comp (fderiv ℝ G q)) v=_
    rw [hd]; rfl
  have h:=normalControlProjectionLower n n₀ ((fderiv ℝ G q) v) hunit (htan v) hclose
  rw [←normalProjectionCLM_apply,hproj,I.norm_map] at h
  exact h

#print axioms projectedChartDerivativeInjective
#print axioms projectedInverseDerivativeBound
end
end LuRowlettLogPotential
