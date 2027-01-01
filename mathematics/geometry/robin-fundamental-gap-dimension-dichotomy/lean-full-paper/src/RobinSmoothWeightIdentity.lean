import RobinSmoothMultiplierAE
import RobinScalePhysicalForm
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 900000
theorem smooth_weight_partial_identity (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) (i : Fin dim) :
    ‖partialMap K.carrier i (mulH1 K m u).val‖^2=
      ⟪partialMap K.carrier i u.val,partialMap K.carrier i (mulH1 K m (mulH1 K m u)).val⟫_ℝ+
      ‖mulBulkDerivative K m i (H1Mass K u)‖^2 := by
  rw [EndoConnected.endo_Lp_norm_sq,MeasureTheory.L2.inner_def,EndoConnected.endo_Lp_norm_sq]
  rw [←integral_add (MeasureTheory.L2.integrable_inner _ _) (Lp.memLp (mulBulkDerivative K m i (H1Mass K u))).integrable_sq]
  apply integral_congr_ae
  filter_upwards [smooth_mul_partial_ae K m u i,smooth_mul_double_partial_ae K m u i,
    robin_mul_ae (BulkMeasure K.carrier) (bulkPartial i m.f) (partial_continuous m.diff i).aestronglyMeasurable m.C m.nonneg
      (Eventually.of_forall (m.gradBound i)) (H1Mass K u)] with z h1 h2 h3
  rw [h1,h2]
  change _ = (m.f z^2*partialMap K.carrier i u.val z+2*m.f z*bulkPartial i m.f z*H1Mass K u z)*
    partialMap K.carrier i u.val z+(mulBulkDerivative K m i (H1Mass K u) z)^2
  rw [show mulBulkDerivative K m i (H1Mass K u) z=bulkPartial i m.f z*H1Mass K u z from h3]
  ring
theorem smooth_weight_mass_identity (K : Region dim) (m : SmoothMultiplier dim) (u : H1 K) :
    ‖H1Mass K (mulH1 K m u)‖^2=
      ⟪H1Mass K u,H1Mass K (mulH1 K m (mulH1 K m u))⟫_ℝ := by
  rw [EndoConnected.endo_Lp_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smooth_mul_mass_ae K m u,smooth_mul_double_mass_ae K m u] with z h1 h2
  rw [h1,h2]
  change _ = (m.f z^2*H1Mass K u z)*H1Mass K u z
  ring
theorem smooth_weight_trace_identity (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : H1 K.region) :
    ‖H1Trace K (mulH1 K.region m u)‖^2=
      ⟪H1Trace K u,H1Trace K (mulH1 K.region m (mulH1 K.region m u))⟫_ℝ := by
  rw [EndoConnected.endo_Lp_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [smooth_mul_trace_ae K m u,smooth_mul_double_trace_ae K m u] with z h1 h2
  rw [h1,h2]
  change _ = (m.f z^2*H1Trace K u z)*H1Trace K u z
  ring
theorem smooth_weight_eigen_identity (K : CenteredRegion dim) {β E : ℝ} (u : H1 K.region)
    (hu : WeakRobinEigen K β E u) (m : SmoothMultiplier dim) :
    robinActualQ K β (mulH1 K.region m u)-E*‖H1Mass K.region (mulH1 K.region m u)‖^2=
      ∑ i : Fin dim,‖mulBulkDerivative K.region m i (H1Mass K.region u)‖^2 := by
  have H:=hu (mulH1 K.region m (mulH1 K.region m u))
  unfold robinActualQ
  simp_rw [smooth_weight_partial_identity K.region m u]
  rw [Finset.sum_add_distrib,smooth_weight_trace_identity K m u,smooth_weight_mass_identity K.region m u]
  unfold robinBilinear at H
  linarith
#print axioms smooth_weight_partial_identity
#print axioms smooth_weight_mass_identity
#print axioms smooth_weight_trace_identity
#print axioms smooth_weight_eigen_identity
end RobinFull
