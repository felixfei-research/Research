import RobinAlignedRemainderBulk
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 800000
theorem aligned_axial_ae (K : DiameterAlignedBody) {p : ℝ→Prop}
    (hm : MeasurableSet {x|p x}) (hp : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),p x) :
    ∀ᵐ z ∂BulkMeasure (alignedRobinRegion K).carrier,p (euclideanX z) := by
  let S : Set ℝ := {x|x∈Ioo (0:ℝ) 1 ∧ ¬p x}
  have hS : MeasurableSet S:=measurableSet_Ioo.inter hm.compl
  have h0 : volume S=0 := by
    have H:=ae_iff.mp hp
    change (volume.restrict (Ioo (0:ℝ) 1)) ({x|p x}ᶜ)=0 at H

    rw [Measure.restrict_apply hm.compl] at H
    have he : S=({x|p x}ᶜ ∩ Ioo (0:ℝ) 1) := by ext x; simp [S,and_comm]
    rwa [he]
  have hProd : (volume:Measure (ℝ×ℝ)) (S×ˢ(univ:Set ℝ))=0 := by
    change ((volume:Measure ℝ).prod volume) (S×ˢ(univ:Set ℝ))=0
    rw [Measure.prod_prod,h0,zero_mul]
  have hPre : (volume:Measure (Point 2)) (euclideanCoordinates ⁻¹' (S×ˢ(univ:Set ℝ)))=0 := by
    rw [euclideanCoordinates_volumePreserving.measure_preimage (hS.prod MeasurableSet.univ).nullMeasurableSet,hProd]
  apply ae_iff.mpr
  have hm' : MeasurableSet {z : Point 2|¬p (euclideanX z)} :=
    hm.compl.preimage euclideanX_lipschitz.continuous.measurable
  unfold BulkMeasure
  rw [Measure.restrict_apply hm']
  apply measure_mono_null _ hPre
  intro z hz
  have hZ : planeCart (euclideanX z) (euclideanY z)∈(alignedRobinRegion K).carrier:=by simpa only [planeCart_reconstruct] using hz.2
  exact ⟨⟨(aligned_planar_mem.1 hZ).1,hz.1⟩,mem_univ _⟩
theorem aligned_fiber_coeff_sub_ae (K : DiameterAlignedBody) (β : ℝ) {f g : Point 2→ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier))
    (hg : MemLp g 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
      alignedFiberCoeff K β (fun z=>f z-g z) x=alignedFiberCoeff K β f x-alignedFiberCoeff K β g x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,aligned_l2_fiber_ae K hmf hf,aligned_l2_fiber_ae K hmg hg] with x hx hF hG
  have hM:=aligned_fiber_mode_memLp K β hx
  have hfI : Integrable (fun y=>f (planeCart x y)*alignedFiberMode K β (x,y)) (volume.restrict (Ioo (K.floor x) (K.roof x))) :=
    hF.integrable_mul hM
  have hgI : Integrable (fun y=>g (planeCart x y)*alignedFiberMode K β (x,y)) (volume.restrict (Ioo (K.floor x) (K.roof x))) :=
    hG.integrable_mul hM
  unfold alignedFiberCoeff
  simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true,sub_mul]
  rw [integral_sub hfI hgI,sub_div]
theorem aligned_bulk_remainder_sub_ae (K : DiameterAlignedBody) (β : ℝ) {f g : Point 2→ℝ}
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier))
    (hg : MemLp g 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    alignedBulkRemainder K β (fun z=>f z-g z) =ᶠ[ae (BulkMeasure (alignedRobinRegion K).carrier)]
      fun z=>alignedBulkRemainder K β f z-alignedBulkRemainder K β g z := by
  have H := aligned_axial_ae K (measurableSet_eq_fun
    (aligned_fiber_coeff_measurable K β (hmf.sub hmg))
    ((aligned_fiber_coeff_measurable K β hmf).sub (aligned_fiber_coeff_measurable K β hmg)))
    (aligned_fiber_coeff_sub_ae K β hmf hmg hf hg)
  filter_upwards [H] with z hz
  unfold alignedBulkRemainder alignedFiberRemainder
  change alignedFiberCoeff K β (fun z=>f z-g z) (euclideanCoordinates z).1 =
    alignedFiberCoeff K β f (euclideanCoordinates z).1-alignedFiberCoeff K β g (euclideanCoordinates z).1 at hz
  rw [hz]
  ring
#print axioms aligned_axial_ae
#print axioms aligned_fiber_coeff_sub_ae
#print axioms aligned_bulk_remainder_sub_ae
end RobinFull
