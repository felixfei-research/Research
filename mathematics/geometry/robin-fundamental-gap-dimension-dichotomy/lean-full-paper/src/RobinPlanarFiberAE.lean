import RobinColumnLocalProfile
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1050000
theorem planar_fiber_ae (K : Region 2) {p : Point 2→Prop} (hm : MeasurableSet {z|p z})
    (h : ∀ᵐ z ∂BulkMeasure K.carrier,p z) :
    ∀ᵐ x ∂(volume:Measure ℝ),∀ᵐ y ∂volume.restrict (convexOpenFiber K x),p (planeCart x y) := by
  have H : ∀ᵐ z ∂(volume:Measure (Point 2)),z∈K.carrier→p z:=
    (ae_restrict_iff' K.open_carrier.measurableSet).mp h
  have H' : ∀ᵐ q : ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),planeCart q.1 q.2∈K.carrier→p (planeCart q.1 q.2) :=
    ((euclideanCoordinates_volumePreserving.symm euclideanCoordinates).quasiMeasurePreserving.ae H)
  filter_upwards [Measure.ae_ae_of_ae_prod H'] with x hx
  exact (ae_restrict_iff' (convex_open_fiber_open K x).measurableSet).mpr hx
theorem planar_fiber_mean_readout (K : Region 2) {f : Point 2→ℝ} {F : ℝ→ℝ}
    (hf : Measurable f) (hF : Measurable F) (h : f=ᵐ[BulkMeasure K.carrier] fun z=>F (euclideanX z)) :
    ∀ᵐ x ∂(volume:Measure ℝ),planarSliceIntegral K f x=planarSliceIntegral K (fun _=>1) x*F x := by
  have H:=planar_fiber_ae K (measurableSet_eq_fun hf (hF.comp euclideanX_lipschitz.continuous.measurable)) h
  filter_upwards [H] with x hx
  rw [convex_fiber_integral,convex_fiber_integral]
  have he : (∫ y in convexOpenFiber K x,f (planeCart x y))=∫ y in convexOpenFiber K x,F x := by
    apply integral_congr_ae
    exact hx
  rw [he,integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one]
theorem planar_fiber_local_readout (K : Region 2) {f : Point 2→ℝ} {F : ℝ→ℝ}
    (hf : Measurable f) (hF : Measurable F) {I : Set ℝ} (hI : MeasurableSet I)
    (h : ∀ᵐ z ∂BulkMeasure K.carrier,euclideanX z∈I→f z=F (euclideanX z)) :
    ∀ᵐ x ∂(volume:Measure ℝ),x∈I→planarSliceIntegral K f x=planarSliceIntegral K (fun _=>1) x*F x := by
  have hm : MeasurableSet {z : Point 2|euclideanX z∈I→f z=F (euclideanX z)} := by
    have he : {z : Point 2|euclideanX z∈I→f z=F (euclideanX z)}=(euclideanX ⁻¹' I)ᶜ∪{z | f z=F (euclideanX z)} := by
      ext z; simp [imp_iff_not_or]
    rw [he]
    exact (hI.preimage euclideanX_lipschitz.continuous.measurable).compl.union
      (measurableSet_eq_fun hf (hF.comp euclideanX_lipschitz.continuous.measurable))
  have H:=planar_fiber_ae K hm h
  filter_upwards [H] with x hx hX
  rw [convex_fiber_integral,convex_fiber_integral]
  have he : (∫ y in convexOpenFiber K x,f (planeCart x y))=∫ y in convexOpenFiber K x,F x := by
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    exact hy hX
  rw [he,integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one]
#print axioms planar_fiber_ae
#print axioms planar_fiber_mean_readout
#print axioms planar_fiber_local_readout
end RobinFull
