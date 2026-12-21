import SteklovActualDiameterNormalization
import SteklovActualSharpIsodiametric

/-!
The diameter-product version of the sharp supremum. The equality of
the unnormalized and normalized spectra ranges follows from the actual
normalization of each body and the identity similarity on already
normalized bodies. Similarity covariance of the classical spectrum is
named explicitly; the shape normalization itself is proved.
-/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace SharpSteklov

def DiameterAlignedBody.asActualPlanarConvexBody (B : DiameterAlignedBody) : ActualPlanarConvexBody :=
  ⟨B.carrier,B.compact,B.convex,B.solid⟩

theorem DiameterAlignedBody.actual_euclidean_diameter_eq_one (B : DiameterAlignedBody) :
    Metric.diam B.carrier=1 := by
  apply le_antisymm B.diameter_le_one
  have hD := Metric.dist_le_diam_of_mem B.compact.isBounded B.left_point B.right_point
  have hd : dist (planeCart 0 0) (planeCart 1 0)=1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [planeCart_dist_sq]
    norm_num
  simpa only [hd] using hD

/-- The standard scaling of the Euclidean Steklov eigenvalues under
translation, orthogonal change and dilation by the reciprocal physical
diameter. This relates the same actual domains, not arbitrary indices. -/
def ClassicalPlanarSteklovSimilarityScaling
    (bodySpectrum : ActualPlanarConvexBody → ℕ → ℝ)
    (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) : Prop :=
  ∀ (K : ActualPlanarConvexBody) (B : DiameterAlignedBody) (F : Plane ≃ₜ Plane),
    B.carrier=F '' K.carrier →
    (∀ x y : Plane,dist (F x) (F y)=dist x y/Metric.diam K.carrier) →
    ∀ j : ℕ,normalizedSpectrum B j=Metric.diam K.carrier*bodySpectrum K j

theorem actual_diameter_product_range_eq_normalized
    (bodySpectrum : ActualPlanarConvexBody → ℕ → ℝ)
    (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ)
    (hScale : ClassicalPlanarSteklovSimilarityScaling bodySpectrum normalizedSpectrum) (n : ℕ) :
    (Set.range fun K : ActualPlanarConvexBody => Metric.diam K.carrier*bodySpectrum K n) =
      (Set.range fun B : DiameterAlignedBody => normalizedSpectrum B n) := by
  ext t
  constructor
  · rintro ⟨K,rfl⟩
    obtain ⟨B,F,_,_,_,_,_,_,_,hB,hF⟩ := K.actual_diameter_normalization
    exact ⟨B,hScale K B F hB hF n⟩
  · rintro ⟨B,rfl⟩
    let K := B.asActualPlanarConvexBody
    have hD : Metric.diam K.carrier=1 := B.actual_euclidean_diameter_eq_one
    have hF : ∀ x y : Plane,dist ((Homeomorph.refl Plane) x) ((Homeomorph.refl Plane) y)
        =dist x y/Metric.diam K.carrier := by
      intro x y
      change dist x y=dist x y/Metric.diam K.carrier
      rw [hD,div_one]
    have hB : B.carrier=(Homeomorph.refl Plane) '' K.carrier := by
      change B.carrier=id '' B.carrier
      rw [Set.image_id]
    exact ⟨K,(hScale K B (Homeomorph.refl Plane) hB hF n).symm⟩

theorem actual_sharp_high_index_diameter_product_limit
    (bodySpectrum : ActualPlanarConvexBody → ℕ → ℝ)
    (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) (σ : ℝ → ℝ → ℕ → ℝ)
    (hConvex : ClassicalPlanarSteklovSpectralFamily normalizedSpectrum)
    (hSep : ∀ a h,0<h → h<a → ClassicalRectangleSeparatedSpectrum a h (σ a h))
    (hRectScale : ClassicalRectangleNormalizationScaling normalizedSpectrum σ)
    (hBodyScale : ClassicalPlanarSteklovSimilarityScaling bodySpectrum normalizedSpectrum) :
    Tendsto (fun n : ℕ =>
      sSup (Set.range fun K : ActualPlanarConvexBody => Metric.diam K.carrier*bodySpectrum K n)/(n:ℝ))
      atTop (𝓝 (Real.pi/stripAlpha)) := by
  have hE (n : ℕ) :
      sSup (Set.range fun K : ActualPlanarConvexBody => Metric.diam K.carrier*bodySpectrum K n) =
        actualConvexDiameterOneSteklovSupremum normalizedSpectrum n := by
    unfold actualConvexDiameterOneSteklovSupremum
    rw [actual_diameter_product_range_eq_normalized bodySpectrum normalizedSpectrum hBodyScale n]
  simpa only [hE] using (actual_convex_high_index_isodiametric_sharp normalizedSpectrum σ hConvex hSep hRectScale).1

#print axioms actual_sharp_high_index_diameter_product_limit
end SharpSteklov
