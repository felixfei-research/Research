import RobinScalePhysicalForm
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
def scaleNormalize (dim : ℕ) (a : ℝ) : ℝ := (Real.sqrt (a^dim))⁻¹
theorem scale_normalize_pos (a : ℝ) (ha : 0<a) : 0<scaleNormalize dim a := by
  unfold scaleNormalize
  positivity
theorem scale_normalize_sq (a : ℝ) (ha : 0<a) : scaleNormalize dim a^2=(a^dim)⁻¹ := by
  unfold scaleNormalize
  rw [inv_pow,Real.sq_sqrt (pow_nonneg ha.le dim)]
def scaleNormEquiv (K : Region dim) (a : ℝ) (ha : 0<a) : H1 K≃ₗ[ℝ]H1 (scaledRegion K a ha) :=
  (LinearEquiv.ofBijective (scaleH1 K a ha).toLinearMap (scale_H1_bijective K a ha)).trans
    (LinearEquiv.smulOfNeZero ℝ (H1 (scaledRegion K a ha)) (scaleNormalize dim a) (scale_normalize_pos a ha).ne')
theorem scale_norm_equiv_apply (K : Region dim) (a : ℝ) (ha : 0<a) (u : H1 K) :
    scaleNormEquiv K a ha u=scaleNormalize dim a • scaleH1 K a ha u := rfl
#print axioms scaleNormEquiv
#print axioms scale_norm_equiv_apply
end RobinFull
