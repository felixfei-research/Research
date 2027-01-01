import RobinStripShear
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem plane_x_ae {p:ℝ→Prop} (h:∀ᵐ x ∂(volume:Measure ℝ),p x):
    ∀ᵐ z ∂(volume:Measure (Point 2)),p (euclideanX z) := by
  have H:=Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=(volume:Measure ℝ)) |>.ae h
  exact euclideanCoordinates_volumePreserving.quasiMeasurePreserving.ae H
theorem plane_graph_ae_ne (a b:ℝ) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),euclideanY z≠a*euclideanX z+b := by
  have h:∀ᵐ t ∂(volume:Measure ℝ),t≠0:=by
    rw [ae_iff]
    simpa using (measure_singleton (μ:=(volume:Measure ℝ)) (0:ℝ))
  have H:=Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ)) (ν:=volume) |>.ae h
  have HH:=((strip_coordinates_preserving a b).symm (stripCoordinates a b)).quasiMeasurePreserving.ae H
  filter_upwards [HH] with z hz hZ
  apply hz
  change euclideanY z-(a*euclideanX z+b)=0
  linarith
theorem limit_strip_indicator_ae (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b:ℝ)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b))) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),euclideanX z∈J→
      (∀ᶠ n in atTop,z∈(localizedRegion (K n) (β n) (hβ n)).carrier ↔ z∈limitStrip J a b) := by
  have H:=localized_strip_pointwise K β hβ J a b hS hR hF
  filter_upwards [plane_graph_ae_ne a b,plane_graph_ae_ne a (b+1)] with z hz hz' hx
  by_cases hZ:z∈limitStrip J a b
  · exact (H.1 z hZ).mono fun n hn=>iff_of_true hn hZ
  · have hY:euclideanY z<a*euclideanX z+b ∨ a*euclideanX z+b+1<euclideanY z:=by
      by_contra h
      push_neg at h
      apply hZ
      exact ⟨hx,lt_of_le_of_ne h.1 (Ne.symm hz),lt_of_le_of_ne h.2 (by intro he;apply hz';linarith)⟩
    exact (H.2 z hx hY).mono fun n hn=>iff_of_false hn hZ
#print axioms plane_x_ae
#print axioms plane_graph_ae_ne
#print axioms limit_strip_indicator_ae
end RobinFull
