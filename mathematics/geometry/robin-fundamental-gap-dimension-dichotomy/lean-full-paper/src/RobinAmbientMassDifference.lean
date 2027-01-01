import RobinAmbientSmoothConvergence
import RobinTraceApproximation
noncomputable section
open Filter Set MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem ambient_mass_difference_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (u : ∀ n,H1 (D n)) (v : H1 K)
    (hu : Tendsto (fun n=>ambientEmbed (D n) A (massMap (D n).carrier (u n).val)) atTop
      (𝓝 (ambientEmbed K A (massMap K.carrier v.val))))
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun n=>‖massMap (D n).carrier (u n-H1SmoothValue (D n) f hf).val‖) atTop
      (𝓝 ‖massMap K.carrier (v-H1SmoothValue K f hf).val‖) := by
  have H := (hu.sub (ambient_smooth_mass_converges A D K hDA hKA hD hf)).norm
  have he (n : ℕ) : ‖ambientEmbed (D n) A (massMap (D n).carrier (u n).val)-
      ambientEmbed (D n) A (massMap (D n).carrier (H1SmoothValue (D n) f hf).val)‖ =
      ‖massMap (D n).carrier (u n-H1SmoothValue (D n) f hf).val‖ := by
    rw [←ambient_embed_sub,ambient_embed_norm _ _ (hDA n)]
    simp only [Submodule.coe_sub,map_sub]
  have he₀ : ‖ambientEmbed K A (massMap K.carrier v.val)-
      ambientEmbed K A (massMap K.carrier (H1SmoothValue K f hf).val)‖ =
      ‖massMap K.carrier (v-H1SmoothValue K f hf).val‖ := by
    rw [←ambient_embed_sub,ambient_embed_norm _ _ hKA]
    simp only [Submodule.coe_sub,map_sub]
  simp_rw [he] at H
  rw [he₀] at H
  exact H
#print axioms ambient_mass_difference_converges
end RobinFull
