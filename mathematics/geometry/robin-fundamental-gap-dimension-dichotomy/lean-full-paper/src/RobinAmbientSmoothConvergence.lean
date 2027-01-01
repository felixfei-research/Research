import RobinAmbientSmoothCut
import RobinHausdorffIndicator
import RobinAmbientGraph
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem ambient_smooth_mass_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun n=>ambientEmbed (D n) A (massMap (D n).carrier (H1SmoothValue (D n) f hf).val)) atTop
      (𝓝 (ambientEmbed K A (massMap K.carrier (H1SmoothValue K f hf).val))) := by
  have he (n : ℕ) := ambient_smooth_mass (D n) A (hDA n) hf
  have he₀ := ambient_smooth_mass K A hKA hf
  simp_rw [he]
  rw [he₀]
  exact ambient_cut_fixed_strong A D K hD (smoothBulkLp A f hf.continuous)

theorem ambient_smooth_partial_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin dim) :
    Tendsto (fun n=>ambientEmbed (D n) A (partialMap (D n).carrier i (H1SmoothValue (D n) f hf).val)) atTop
      (𝓝 (ambientEmbed K A (partialMap K.carrier i (H1SmoothValue K f hf).val))) := by
  have he (n : ℕ) := ambient_smooth_partial (D n) A (hDA n) hf i
  have he₀ := ambient_smooth_partial K A hKA hf i
  simp_rw [he]
  rw [he₀]
  exact ambient_cut_fixed_strong A D K hD (smoothBulkLp A (bulkPartial i f) (partial_continuous hf i))

theorem ambient_smooth_graph_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun n=>ambientGraph (D n) A (H1SmoothValue (D n) f hf)) atTop (𝓝 (ambientGraph K A (H1SmoothValue K f hf))) :=
  graphTuple_tendsto A (ambient_smooth_mass_converges A D K hDA hKA hD hf)
    (ambient_smooth_partial_converges A D K hDA hKA hD hf)

theorem ambient_smooth_H1_norm_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun n=>‖H1SmoothValue (D n) f hf‖) atTop (𝓝 ‖H1SmoothValue K f hf‖) := by
  have H := (ambient_smooth_graph_converges A D K hDA hKA hD hf).norm
  have he (n : ℕ) := ambient_graph_norm (D n) A (hDA n) (H1SmoothValue (D n) f hf)
  have he₀ := ambient_graph_norm K A hKA (H1SmoothValue K f hf)
  simpa only [he,he₀] using H
#print axioms ambient_smooth_mass_converges
#print axioms ambient_smooth_partial_converges
#print axioms ambient_smooth_graph_converges
#print axioms ambient_smooth_H1_norm_converges
end RobinFull
