import RobinScaleNormalizedMass
import RobinPhysicalTrial
import RobinGenericTrialTransport
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem robin_actual_Q_smul (K : CenteredRegion dim) (β t : ℝ) (u : H1 K.region) :
    robinActualQ K β (t•u)=t^2*robinActualQ K β u := by
  unfold robinActualQ
  change (∑ i : Fin dim,‖partialMap K.region.carrier i (t•u.val)‖^2)+β*‖H1Trace K (t•u)‖^2=_
  simp_rw [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←Finset.mul_sum]
  ring

theorem scale_norm_Q (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (β : ℝ) (u : H1 K.region) :
    robinActualQ (scaledCentered K a ha) β (scaleNormEquiv K.region a ha u)=a⁻¹^2*robinActualQ K (a*β) u := by
  rw [scale_norm_equiv_apply,robin_actual_Q_smul,scale_normalize_sq a ha,robin_actual_Q_scale K a ha hd β u,
    ←mul_assoc,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero dim ha.ne'),one_mul]
#print axioms robin_actual_Q_smul
#print axioms scale_norm_Q
end RobinFull
