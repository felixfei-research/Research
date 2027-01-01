import RobinPlaneInteriorEquation
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
open SemidiskPhysical
set_option maxHeartbeats 1600000

theorem robin_planar_convolution_equation (K : CenteredRegion 2) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) {ε : ℝ} (hε : 0<ε)
    (x : ℝ×ℝ) (hx : closedBall x ε⊆planarRegion K.region) :
    planarLaplacian (mollify ε hε (planarZeroMass K.region u)) x =
      -lam * mollify ε hε (planarZeroMass K.region u) x := by
  let f := planarZeroMass K.region u
  let k := mollKernel ε hε
  have hk := mollKernel_smooth ε hε
  have hkc := mollKernel_compact ε hε
  have hf : LocallyIntegrable f volume := (planar_zero_memLp K.region u).locallyIntegrable (by norm_num)
  have ht := planar_weak_helmholtz K hu (reflect_test_smooth hk x) (reflect_test_support hkc x)
    ((reflect_test_tsupport (mollKernel_tsupport ε hε) x).trans hx)
  change planarLaplacian (smoothConvolution k f) x = -lam*smoothConvolution k f x
  rw [smoothConvolution_lap hk hkc hf,smoothConvolution_apply]
  simp_rw [reflect_test_lap hk x] at ht
  simpa only [f,k,mul_comm] using ht

theorem robin_mollify_nonnegative (K : CenteredRegion 2) {β : ℝ} {u : H1 K.region}
    (hu : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region u z)
    {ε : ℝ} (hε : 0<ε) (x : ℝ×ℝ) :
    0≤mollify ε hε (planarZeroMass K.region u) x := by
  unfold mollify
  rw [smoothConvolution_apply]
  apply integral_nonneg_of_ae
  filter_upwards [planar_zero_nonneg K.region u hu] with z hz
  exact mul_nonneg hz (mollKernel_nonneg ε hε _)

#print axioms robin_planar_convolution_equation
#print axioms robin_mollify_nonnegative
end RobinFull
