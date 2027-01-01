import RobinStripShear
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
theorem strip_frontier_ae (J:Set ℝ) (hJ:IsOpen J) (hConv:Convex ℝ J):
    ∀ᵐ z ∂(volume:Measure (Point 2)),euclideanX z∈closure J→euclideanX z∈J := by
  have H: (volume:Measure (Point 2)) {z|euclideanX z∈frontier J}=0:=by
    have hEq:{z:Point 2|euclideanX z∈frontier J}=euclideanCoordinates ⁻¹' ((frontier J)×ˢ(univ:Set ℝ)):=by
      ext z
      simp only [mem_setOf_eq,mem_preimage,mem_prod,mem_univ,and_true]
      change euclideanX z ∈ frontier J ↔ euclideanX z ∈ frontier J
      rfl
    rw [hEq,euclideanCoordinates_volumePreserving.measure_preimage (isClosed_frontier.measurableSet.prod MeasurableSet.univ).nullMeasurableSet]
    change ((volume:Measure ℝ).prod volume) ((frontier J)×ˢ(univ:Set ℝ))=0
    rw [Measure.prod_prod,hConv.addHaar_frontier volume,zero_mul]
  have hA:∀ᵐ z ∂(volume:Measure (Point 2)),euclideanX z∉frontier J:=by
    rw [ae_iff]
    simpa using H
  filter_upwards [hA] with z hz h
  by_contra hN
  exact hz (by rw [frontier,hJ.interior_eq];exact ⟨h,hN⟩)
#print axioms strip_frontier_ae
end RobinFull
