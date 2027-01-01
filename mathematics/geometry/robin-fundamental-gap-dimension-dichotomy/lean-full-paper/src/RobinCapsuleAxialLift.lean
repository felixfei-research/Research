import RobinCapsuleNormalizedForms
import RobinCapsuleCrossChart
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1700000
def capAxialLift (d:ℕ) (p:ℝ→ℝ):Ambient d→ℝ:=p∘capsuleAxial d
theorem cap_axial_lift_smooth (d:ℕ) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p):ContDiff ℝ 1 (capAxialLift d p):=hp.comp (capCoordinate (0:Fin (d+2))).contDiff
theorem cap_axial_lift_pull (d:ℕ) (ε:ℝ) (p:ℝ→ℝ) (x:ℝ) (y:CrossSection d):capAxialLift d p (capCrossPull d ε (x,y))=p x := by
  unfold capAxialLift capCrossPull capsuleAxial
  rw [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
theorem cap_axial_lift_partial (d:ℕ) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p) (z:Ambient d) (i:Fin (d+2)):
    bulkPartial i (capAxialLift d p) z=if i=0 then deriv p (capsuleAxial d z) else 0 := by
  have H:=((hp.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z (capCoordinate (0:Fin (d+2))).hasFDerivAt).fderiv
  unfold bulkPartial capAxialLift
  change (fderiv ℝ (p∘capCoordinate (0:Fin (d+2))) z) _=_
  rw [H]
  change deriv p (capsuleAxial d z)*(EuclideanSpace.single i (1:ℝ)) 0=_
  by_cases hi:i=0 <;> simp [EuclideanSpace.single_apply,hi,Ne.symm]
theorem cap_axial_lift_gradient (d:ℕ) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p) (z:Ambient d):
    gradientSq (capAxialLift d p) z=(deriv p (capsuleAxial d z))^2 := by
  unfold gradientSq
  simp_rw [cap_axial_lift_partial d hp,ite_pow,zero_pow (by decide:2≠0)]
  simp
#print axioms cap_axial_lift_smooth
#print axioms cap_axial_lift_pull
#print axioms cap_axial_lift_partial
#print axioms cap_axial_lift_gradient
end RobinFull
