import RobinAlignedRemainderL2
import RobinWeightedSquareConvergence
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem aligned_weighted_memLp_square (K : DiameterAlignedBody) {f : Point 2→ℝ}
    (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier))
    {w : ℝ→ℝ} (hm : Measurable w) {C : ℝ} (hC : 0≤C) (hB : ∀ x,|w x|≤C) :
    Integrable (fun z=>w (euclideanX z)*f z^2) (BulkMeasure (alignedRobinRegion K).carrier) := by
  apply (hf.integrable_sq.const_mul C).mono' (((hm.comp euclideanX_lipschitz.continuous.measurable).aestronglyMeasurable).mul (hf.aestronglyMeasurable.pow 2))
  apply ae_of_all
  intro z
  change ‖w (euclideanX z)*f z^2‖≤C*f z^2

  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (f z))]
  exact mul_le_mul_of_nonneg_right (hB _) (sq_nonneg _)
theorem aligned_weighted_bulk_fubini (K : DiameterAlignedBody) {f : Point 2→ℝ}
    (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier))
    {w : ℝ→ℝ} (hm : Measurable w) {C : ℝ} (hC : 0≤C) (hB : ∀ x,|w x|≤C) :
    (∫ z,w (euclideanX z)*f z^2 ∂BulkMeasure (alignedRobinRegion K).carrier)=
      ∫ x in Ioo (0:ℝ) 1,w x*(∫ y in Ioo (K.floor x) (K.roof x),f (planeCart x y)^2) := by
  rw [aligned_bulk_fubini K (aligned_weighted_memLp_square K hf hm hC hB)]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ y in Ioo (K.floor x) (K.roof x),w x*f (planeCart x y)^2)=_
  rw [integral_const_mul]
theorem aligned_weighted_fiber_lower (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β)
    {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ→ℝ} (ha : Measurable a) (hb : Measurable b)
    {C : ℝ} (hC : 0≤C) (haB : ∀ x,|a x|≤C) (hbB : ∀ x,|b x|≤C)
    (haL : ∀ x∈Ioo (0:ℝ) 1,a x≤alignedFiberGround K β x)
    (hbL : ∀ x∈Ioo (0:ℝ) 1,b x≤alignedFiberGap K β x) :
    (∫ z,a (euclideanX z)*f z^2 ∂BulkMeasure (alignedRobinRegion K).carrier)+
      (∫ z,b (euclideanX z)*(alignedBulkRemainder K β f z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier)≤
      (∫ z,(lineDeriv ℝ f z (planeCart 0 1))^2 ∂BulkMeasure (alignedRobinRegion K).carrier)+
        β*(∫ z,f z^2 ∂alignedSurface K) := by
  let J:=alignedRobinRegion K
  have hF : MemLp f 2 (BulkMeasure J.carrier):=
    cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet hf.continuous
  have hR:=aligned_bulk_remainder_memLp K β hf.continuous.measurable hF
  rw [aligned_weighted_bulk_fubini K hF ha hC haB,aligned_weighted_bulk_fubini K hR hb hC hbB]
  have hA : Integrable (fun x=>a x*(∫ y in Ioo (K.floor x) (K.roof x),f (planeCart x y)^2)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (aligned_slice_integrability K hF.integrable_sq).bdd_mul ha.aestronglyMeasurable ⟨C,fun x=>by simpa [Real.norm_eq_abs] using haB x⟩
  have hB : Integrable (fun x=>b x*(∫ y in Ioo (K.floor x) (K.roof x),(alignedBulkRemainder K β f (planeCart x y))^2)) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (aligned_slice_integrability K hR.integrable_sq).bdd_mul hb.aestronglyMeasurable ⟨C,fun x=>by simpa [Real.norm_eq_abs] using hbB x⟩
  have hP:=aligned_fiber_potential_integrable K hβ hf
  have hX:=aligned_fiber_excess_integrable K hβ hf
  have hAP := integral_mono_ae hA hP (show ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
      a x*(∫ y in Ioo (K.floor x) (K.roof x),f (planeCart x y)^2)≤alignedFiberPotential K β f x from by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold alignedFiberPotential
    simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
    exact mul_le_mul_of_nonneg_right (haL x hx) (integral_nonneg (fun _=>sq_nonneg _)))
  have hBX := integral_mono_ae hB hX (show ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
      b x*(∫ y in Ioo (K.floor x) (K.roof x), (alignedBulkRemainder K β f (planeCart x y))^2)≤alignedFiberExcess K β f x from by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    unfold alignedFiberExcess alignedBulkRemainder
    simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true,show ∀ y : ℝ,euclideanCoordinates (planeCart x y)=(x,y) from fun _=>rfl]
    exact mul_le_mul_of_nonneg_right (hbL x hx) (integral_nonneg (fun _=>sq_nonneg _)))
  exact (add_le_add hAP hBX).trans (aligned_fiber_integrated_lower K hβ hf)
#print axioms aligned_weighted_memLp_square
#print axioms aligned_weighted_bulk_fubini
#print axioms aligned_weighted_fiber_lower
end RobinFull
