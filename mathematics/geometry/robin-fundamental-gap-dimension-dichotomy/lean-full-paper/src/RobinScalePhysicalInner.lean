import RobinScaleNormalizedForms
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem scale_norm_mass_inner (K : Region dim) (a : ℝ) (ha : 0<a) (u v : H1 K) :
    ⟪H1Mass (scaledRegion K a ha) (scaleNormEquiv K a ha u),
      H1Mass (scaledRegion K a ha) (scaleNormEquiv K a ha v)⟫_ℝ=
      ⟪H1Mass K u,H1Mass K v⟫_ℝ := by
  let D := scaledRegion K a ha
  let L := scaleNormEquiv K a ha
  have h (w : H1 K) : ‖H1Mass D (L w)‖^2=‖H1Mass K w‖^2 := scale_norm_mass_sq K a ha w
  have H := h (u+v)
  rw [map_add,map_add,map_add,norm_add_sq_real,norm_add_sq_real,h u,h v] at H
  exact (show ⟪H1Mass D (L u),H1Mass D (L v)⟫_ℝ=⟪H1Mass K u,H1Mass K v⟫_ℝ by linarith)
#print axioms scale_norm_mass_inner
end RobinFull
