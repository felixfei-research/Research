import RobinScaleNormEquiv
import RobinPhysicalTrial
import RobinGenericTrialTransport
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem scale_norm_mass_sq (K : Region dim) (a : ℝ) (ha : 0<a) (u : H1 K) :
    ‖massMap (scaledRegion K a ha).carrier (scaleNormEquiv K a ha u).val‖^2=‖massMap K.carrier u.val‖^2 := by
  let D := scaledRegion K a ha
  let c := scaleNormalize dim a
  have h0 : (scaleNormEquiv K a ha u).val = c • scaleBulkGraph K a ha u.val :=
    congrArg Subtype.val (scale_norm_equiv_apply K a ha u)
  have H := congrArg (fun v : BulkGraph D.carrier=>‖massMap D.carrier v‖^2) h0
  refine H.trans ?_
  change ‖massMap D.carrier (c • scaleBulkGraph K a ha u.val)‖^2=_
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_normalize_pos (dim:=dim) a ha),mul_pow]
  change scaleNormalize dim a^2*‖massMap D.carrier (scaleBulkGraph K a ha u.val)‖^2=_
  rw [scale_normalize_sq a ha,scale_graph_mass_sq,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero dim ha.ne'),one_mul]
#print axioms scale_norm_mass_sq
end RobinFull
