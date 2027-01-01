import RobinWeakFormsMatrices
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem ambient_smooth_mass_inner_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Tendsto (fun n=>⟪H1Mass (D n) (H1SmoothValue (D n) f hf),H1Mass (D n) (H1SmoothValue (D n) g hg)⟫_ℝ)
      atTop (𝓝 ⟪H1Mass K (H1SmoothValue K f hf),H1Mass K (H1SmoothValue K g hg)⟫_ℝ) := by
  have H := (ambient_smooth_mass_converges A D K hDA hKA hD hf).inner (𝕜:=ℝ)
    (ambient_smooth_mass_converges A D K hDA hKA hD hg)
  have he (n : ℕ) := ambient_embed_inner (D n) A (hDA n)
    (massMap (D n).carrier (H1SmoothValue (D n) f hf).val)
    (massMap (D n).carrier (H1SmoothValue (D n) g hg).val)
  have he₀ := ambient_embed_inner K A hKA (massMap K.carrier (H1SmoothValue K f hf).val)
    (massMap K.carrier (H1SmoothValue K g hg).val)
  simp_rw [he] at H
  rw [he₀] at H
  exact H
theorem ambient_smooth_partial_inner_converges (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    {f g : Point dim→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin dim) :
    Tendsto (fun n=>⟪partialMap (D n).carrier i (H1SmoothValue (D n) f hf).val,
      partialMap (D n).carrier i (H1SmoothValue (D n) g hg).val⟫_ℝ)
      atTop (𝓝 ⟪partialMap K.carrier i (H1SmoothValue K f hf).val,partialMap K.carrier i (H1SmoothValue K g hg).val⟫_ℝ) := by
  have H := (ambient_smooth_partial_converges A D K hDA hKA hD hf i).inner (𝕜:=ℝ)
    (ambient_smooth_partial_converges A D K hDA hKA hD hg i)
  have he (n : ℕ) := ambient_embed_inner (D n) A (hDA n)
    (partialMap (D n).carrier i (H1SmoothValue (D n) f hf).val)
    (partialMap (D n).carrier i (H1SmoothValue (D n) g hg).val)
  have he₀ := ambient_embed_inner K A hKA (partialMap K.carrier i (H1SmoothValue K f hf).val)
    (partialMap K.carrier i (H1SmoothValue K g hg).val)
  simp_rw [he] at H
  rw [he₀] at H
  exact H
#print axioms ambient_smooth_mass_inner_converges
#print axioms ambient_smooth_partial_inner_converges
end RobinFull
