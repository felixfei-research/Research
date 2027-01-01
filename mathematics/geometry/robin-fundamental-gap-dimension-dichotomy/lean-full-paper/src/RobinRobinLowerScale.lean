import RobinScaleNormalizedForms
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem robin_lower_scale (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (β E : ℝ)
    (H : ∀ v : H1 K.region,E*‖H1Mass K.region v‖^2≤robinActualQ K (a*β) v) :
    ∀ u : H1 (scaledRegion K.region a ha),
      (a⁻¹^2*E)*‖H1Mass (scaledRegion K.region a ha) u‖^2≤robinActualQ (scaledCentered K a ha) β u := by
  let D:=scaledCentered K a ha
  let L:=scaleNormEquiv K.region a ha
  change ∀ u : H1 D.region,(a⁻¹^2*E)*‖H1Mass D.region u‖^2≤robinActualQ D β u
  intro u
  let v:=L.symm u
  have hv : L v=u := LinearEquiv.apply_symm_apply L u
  have hQ : robinActualQ D β (L v)=a⁻¹^2*robinActualQ K (a*β) v:=scale_norm_Q K a ha hd β v
  have hm : ‖H1Mass D.region (L v)‖^2=‖H1Mass K.region v‖^2:=scale_norm_mass_sq K.region a ha v
  rw [hv] at hQ hm
  rw [hQ,hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H v) (sq_nonneg _)
#print axioms robin_lower_scale
end RobinFull
