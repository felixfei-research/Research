import RobinFluxTestBound
import RobinLpAbsCauchy
import RobinPlaneSliceAbs
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 600000
theorem planar_overlap_abs_bound (K : Region 2) (u v : H1 K) :
    (∫ x,|planarOverlap K u v x|)≤‖H1Mass K u‖*‖H1Mass K v‖ :=
  (planar_slice_abs_bound K (planar_overlap_field_integrable K u v)).trans
    (lp_abs_cauchy (BulkMeasure K.carrier) (H1Mass K u) (H1Mass K v))

theorem planar_flux_normalized_bound (K : CenteredRegion 2) {β lam₁ lam₂ : ℝ} {u v : H1 K.region}
    (hu : WeakRobinEigen K β lam₁ u) (hv : WeakRobinEigen K β lam₂ v)
    (hMu : ‖H1Mass K.region u‖=1) (hMv : ‖H1Mass K.region v‖=1)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    |∫ x,f x*planarFlux K.region u v x|≤ |lam₂-lam₁| * (∫ x,|f x|) := by
  have H := planar_flux_test_bound K hu hv hf hc
  have hG := planar_overlap_abs_bound K.region u v
  rw [hMu,hMv,one_mul] at hG
  have hp : 0≤∫ x,|f x| := integral_nonneg fun x=>abs_nonneg (f x)
  have h := mul_le_mul_of_nonneg_left hG
    (mul_nonneg (abs_nonneg (lam₂-lam₁)) hp)
  simpa only [mul_one] using H.trans h
#print axioms planar_overlap_abs_bound
#print axioms planar_flux_normalized_bound
end RobinFull
