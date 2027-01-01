import RobinScaleGraphMap
import RobinScaleGenericSmoothPull
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000

def scaleTracePull (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) :
    Lp ℝ 2 (surfaceMeasure K) →L[ℝ] Lp ℝ 2 (surfaceMeasure (scaledCentered K a ha)) :=
  measurePullCLM _ _ (fun z=>a⁻¹•z) (measurable_const_smul _) (pow_nonneg ha.le _) (scale_surface_inverse_measure K a ha hd)

theorem scale_trace_pull_ae (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    (u : Lp ℝ 2 (surfaceMeasure K)) :
    (scaleTracePull K a ha hd u : Point dim→ℝ)=ᵐ[surfaceMeasure (scaledCentered K a ha)]
      fun z=>u (a⁻¹•z) :=
  measure_pull_ae _ _ _ (measurable_const_smul _) (pow_nonneg ha.le _) (scale_surface_inverse_measure K a ha hd) u
theorem scale_trace_pull_sq (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    (u : Lp ℝ 2 (surfaceMeasure K)) :
    ‖scaleTracePull K a ha hd u‖^2=a^(dim-1)*‖u‖^2 :=
  measure_pull_norm_sq _ _ _ (measurable_const_smul _) (pow_nonneg ha.le _) (scale_surface_inverse_measure K a ha hd) u
#print axioms scale_trace_pull_ae
#print axioms scale_trace_pull_sq
end RobinFull
