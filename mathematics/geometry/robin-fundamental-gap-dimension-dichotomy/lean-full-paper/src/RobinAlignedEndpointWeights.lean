import RobinAlignedPhysicalFiberLower
import RobinAlignedSlopeBounds
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
def alignedWidthExt (K : DiameterAlignedBody) (x : ℝ) := alignedRoofExt K x-alignedFloorExt K x
def alignedEndpointBulkCoeff (K : DiameterAlignedBody) (g : ℝ→ℝ) (z : Point 2) :=
  2*g (euclideanX z)/alignedWidthExt K (euclideanX z)
def alignedEndpointDerivCoeff (K : DiameterAlignedBody) (g : ℝ→ℝ) (z : Point 2) :=
  g (euclideanX z)*(2*euclideanY z-alignedRoofExt K (euclideanX z)-alignedFloorExt K (euclideanX z))/alignedWidthExt K (euclideanX z)
theorem aligned_endpoint_bulk_measurable (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Measurable g) :
    Measurable (alignedEndpointBulkCoeff K g) := by
  unfold alignedEndpointBulkCoeff alignedWidthExt
  exact ((hg.comp euclideanX_lipschitz.continuous.measurable).const_mul 2).div
    (((aligned_roof_measurable K).sub (aligned_floor_measurable K)).comp euclideanX_lipschitz.continuous.measurable)
theorem aligned_endpoint_deriv_measurable (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Measurable g) :
    Measurable (alignedEndpointDerivCoeff K g) := by
  unfold alignedEndpointDerivCoeff alignedWidthExt
  exact ((hg.comp euclideanX_lipschitz.continuous.measurable).mul
    (((euclideanY_lipschitz.continuous.measurable.const_mul 2).sub ((aligned_roof_measurable K).comp euclideanX_lipschitz.continuous.measurable)).sub
      ((aligned_floor_measurable K).comp euclideanX_lipschitz.continuous.measurable))).div
    (((aligned_roof_measurable K).sub (aligned_floor_measurable K)).comp euclideanX_lipschitz.continuous.measurable)
theorem aligned_endpoint_bulk_bound (K : DiameterAlignedBody) {g : ℝ→ℝ} {a C : ℝ} (ha : 0<a) (hC : 0≤C)
    (hg : ∀ x,|g x|≤C) (hs : ∀ x∉Icc a (1-a),g x=0) {z : Point 2} (hz : z∈(alignedRobinRegion K).carrier) :
    |alignedEndpointBulkCoeff K g z|≤2*C/(a*alignedThickness K) := by
  have hZ : planeCart (euclideanX z) (euclideanY z)∈(alignedRobinRegion K).carrier:=by simpa only [planeCart_reconstruct] using hz
  obtain ⟨hx,hy⟩:=aligned_planar_mem.mp hZ
  unfold alignedEndpointBulkCoeff alignedWidthExt alignedRoofExt alignedFloorExt
  simp only [Set.piecewise,hx,if_true]
  by_cases h : euclideanX z∈Icc a (1-a)
  · rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (sub_pos.mpr (aligned_width_positive K hx))]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg _) (by norm_num)) (sub_nonneg.mpr (aligned_width_positive K hx).le)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos ha (aligned_thickness_spec K).2.1) (aligned_width_trim_bound K ha h))
  · rw [hs _ h,mul_zero,zero_div,abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg ha.le (aligned_thickness_spec K).2.1.le)
theorem aligned_endpoint_deriv_bound (K : DiameterAlignedBody) {g : ℝ→ℝ} {C : ℝ}
    (hg : ∀ x,|g x|≤C) {z : Point 2} (hz : z∈(alignedRobinRegion K).carrier) :
    |alignedEndpointDerivCoeff K g z|≤C := by
  have hZ : planeCart (euclideanX z) (euclideanY z)∈(alignedRobinRegion K).carrier:=by simpa only [planeCart_reconstruct] using hz
  obtain ⟨hx,hy⟩:=aligned_planar_mem.mp hZ
  unfold alignedEndpointDerivCoeff alignedWidthExt alignedRoofExt alignedFloorExt
  simp only [Set.piecewise,hx,if_true]
  rw [abs_div,abs_mul,abs_of_pos (sub_pos.mpr (aligned_width_positive K hx))]
  apply (div_le_iff₀ (sub_pos.mpr (aligned_width_positive K hx))).mpr
  apply mul_le_mul (hg _) _ (abs_nonneg _) ((abs_nonneg (g (euclideanX z))).trans (hg (euclideanX z)))
  exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
#print axioms aligned_endpoint_bulk_measurable
#print axioms aligned_endpoint_deriv_measurable
#print axioms aligned_endpoint_bulk_bound
#print axioms aligned_endpoint_deriv_bound
end RobinFull
