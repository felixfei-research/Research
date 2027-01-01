import RobinAlignedEndpointH1
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_weak_axial_test (K : DiameterAlignedBody) {β E : ℝ} {u : H1 (alignedRobinRegion K)}
    (hu : WeakRobinEigen (alignedRobinCentered K) β E u) {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ z,deriv g (euclideanX z)*partialMap (alignedRobinRegion K).carrier 0 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier)+
      β*(∫ z,g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)=
      E*(∫ z,g (euclideanX z)*H1Mass (alignedRobinRegion K) u z ∂BulkMeasure (alignedRobinRegion K).carrier) := by
  let J:=alignedRobinRegion K
  let S:=alignedRobinCentered K
  let v:=H1SmoothValue J (alignedAxialFun g) (aligned_axial_smooth hg)
  have H:=hu v
  unfold robinBilinear at H
  rw [Fin.sum_univ_two] at H
  have h0 : ⟪partialMap J.carrier 0 u.val,partialMap J.carrier 0 v.val⟫_ℝ=
      ∫ z,deriv g (euclideanX z)*partialMap J.carrier 0 u.val z ∂BulkMeasure J.carrier := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_partial_ae J (alignedAxialFun g) (aligned_axial_smooth hg) 0] with z hz
    rw [show partialMap J.carrier 0 v.val z=bulkPartial 0 (alignedAxialFun g) z from hz,aligned_axial_partial hg]
    simp [RCLike.inner_apply]
  have h1 : ⟪partialMap J.carrier 1 u.val,partialMap J.carrier 1 v.val⟫_ℝ=0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [H1_smooth_partial_ae J (alignedAxialFun g) (aligned_axial_smooth hg) 1] with z hz
    rw [show partialMap J.carrier 1 v.val z=bulkPartial 1 (alignedAxialFun g) z from hz,aligned_axial_partial hg]
    simp [RCLike.inner_apply]
  have hT : ⟪H1Trace S u,H1Trace S v⟫_ℝ=∫ z,g (euclideanX z)*H1Trace S u z ∂alignedSurface K := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_trace_ae S (alignedAxialFun g) (aligned_axial_smooth hg)] with z hz
    rw [show H1Trace S v z=alignedAxialFun g z from hz]
    simp [RCLike.inner_apply,alignedAxialFun]
  have hM : ⟪H1Mass J u,H1Mass J v⟫_ℝ=∫ z,g (euclideanX z)*H1Mass J u z ∂BulkMeasure J.carrier := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_mass_ae J (alignedAxialFun g) (aligned_axial_smooth hg)] with z hz
    rw [show H1Mass J v z=alignedAxialFun g z from hz]
    simp [RCLike.inner_apply,alignedAxialFun]
  change ⟪partialMap J.carrier 0 u.val,partialMap J.carrier 0 v.val⟫_ℝ+
      ⟪partialMap J.carrier 1 u.val,partialMap J.carrier 1 v.val⟫_ℝ+β*⟪H1Trace S u,H1Trace S v⟫_ℝ=
        E*⟪H1Mass J u,H1Mass J v⟫_ℝ at H
  rwa [h0,h1,add_zero,hT,hM] at H
#print axioms aligned_weak_axial_test
end RobinFull
