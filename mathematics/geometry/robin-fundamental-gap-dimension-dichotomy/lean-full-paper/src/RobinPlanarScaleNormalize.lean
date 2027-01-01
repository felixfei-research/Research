import RobinPlanarAlignNormalize
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem robin_planar_scale_normalize (K : CenteredRegion 2) :
    ∃ B : DiameterAlignedBody,∀ β≥0,∀ k,
      robinEigenvalue (alignedRobinCentered B) (Metric.diam K.region.carrier*β) k=
        (Metric.diam K.region.carrier)^2*robinEigenvalue K β k := by
  let D:=Metric.diam K.region.carrier
  have hD : 0<D:=robin_region_diam_positive K.region
  let J:=scaledCentered K D⁻¹ (inv_pos.mpr hD)
  have hDiam : Metric.diam J.region.carrier=1 := by
    change Metric.diam (scaledRegion K.region D⁻¹ (inv_pos.mpr hD)).carrier=1
    rw [scaled_actual_diam K.region D⁻¹ (inv_pos.mpr hD)]
    change D⁻¹*D=1
    exact inv_mul_cancel₀ hD.ne'
  obtain ⟨B,hB⟩:=robin_planar_align_unit J hDiam
  refine ⟨B,?_⟩
  intro β hβ k
  rw [hB _ (mul_nonneg hD.le hβ)]
  change robinEigenvalue J (D*β) k=D^2*robinEigenvalue K β k
  unfold J
  rw [robin_eigenvalue_scale K D⁻¹ (inv_pos.mpr hD) (by norm_num) (mul_nonneg hD.le hβ)]
  rw [inv_inv,←mul_assoc,inv_mul_cancel₀ hD.ne',one_mul]
theorem robin_planar_full_of_aligned (c : ℝ) (hc : 0<c)
    (h : ∀ K : DiameterAlignedBody,∀ β≥0,
      c≤robinEigenvalue (alignedRobinCentered K) β 1-robinEigenvalue (alignedRobinCentered K) β 0) :
    ∀ K : CenteredRegion 2,∀ β≥0,
      c/(Metric.diam K.region.carrier)^2≤robinEigenvalue K β 1-robinEigenvalue K β 0 := by
  intro K β hβ
  have hd := robin_region_diam_positive K.region
  obtain ⟨B,hB⟩:=robin_planar_scale_normalize K
  have H:=h B _ (mul_nonneg hd.le hβ)
  rw [hB β hβ 1,hB β hβ 0] at H
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  nlinarith only [H]
#print axioms robin_planar_scale_normalize
#print axioms robin_planar_full_of_aligned
end RobinFull
