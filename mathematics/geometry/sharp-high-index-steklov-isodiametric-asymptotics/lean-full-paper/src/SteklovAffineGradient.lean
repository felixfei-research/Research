import SteklovSmoothRadialJet
import Mathlib.Analysis.InnerProductSpace.Dual
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000
theorem steklov_linear_gradient_norm (A : Plane→L[ℝ]ℝ) :
    (A (EuclideanSpace.single (0:Fin 2) 1))^2+(A (EuclideanSpace.single (1:Fin 2) 1))^2=‖A‖^2 := by
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ Plane).surjective A
  rw [←hv,(InnerProductSpace.toDual ℝ Plane).norm_map,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [InnerProductSpace.toDual_apply,EuclideanSpace.inner_single_right,Real.norm_eq_abs,sq_abs]
theorem steklov_linear_iso_gradient_norm (A : Plane→L[ℝ]ℝ) (U : Plane≃ₗᵢ[ℝ]Plane) :
    ‖A.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖=‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    change ‖A (U z)‖≤‖A‖*‖z‖
    simpa using A.le_opNorm (U z)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    have H: ‖(A.comp U.toContinuousLinearEquiv.toContinuousLinearMap) (U.symm z)‖≤
        ‖A.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖*‖U.symm z‖ :=
      (A.comp U.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (U.symm z)
    simpa using H

def steklovAffineSim (r : ℝ) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane) : Plane→Plane := fun z=>r • U z+b
theorem steklov_affine_sim_smooth (r : ℝ) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane) :
    ContDiff ℝ 1 (steklovAffineSim r U b) := by
  exact (U.toContinuousLinearEquiv.contDiff.const_smul r).add contDiff_const
theorem steklov_affine_sim_gradient (r : ℝ) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    {f : Plane→ℝ} (hf : ContDiff ℝ 1 f) (z : Plane) :
    steklovSmoothGradientSq (f ∘ steklovAffineSim r U b) z =
      r^2*steklovSmoothGradientSq f (steklovAffineSim r U b z) := by
  let L:=U.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : HasFDerivAt (steklovAffineSim r U b) (r • L) z :=
    (L.hasFDerivAt.const_smul r).add_const b
  have H:=((hf.differentiable (by norm_num)).differentiableAt (x:=steklovAffineSim r U b z)).hasFDerivAt.comp z hL
  unfold steklovSmoothGradientSq
  rw [steklov_linear_gradient_norm,steklov_linear_gradient_norm,H.fderiv]
  rw [show (fderiv ℝ f (steklovAffineSim r U b z)).comp (r • L)=r • (fderiv ℝ f (steklovAffineSim r U b z)).comp L by ext y; simp]
  rw [norm_smul,mul_pow,steklov_linear_iso_gradient_norm,Real.norm_eq_abs,sq_abs]
#print axioms steklov_linear_gradient_norm
#print axioms steklov_affine_sim_gradient
end SharpSteklov
