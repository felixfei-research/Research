import SteklovOriginalMain
import SteklovOriginalNondegenerate
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_original_alpha_exact :
    0<stripAlpha ∧ stripAlpha*Real.tanh stripAlpha=1 ∧
    ∀ a : ℝ,0<a→a*Real.tanh a=1→a=stripAlpha := by
  have hEq (x : ℝ) : x*Real.tanh x=evenDisp x := by rw [Real.tanh_eq_sinh_div_cosh];rfl
  refine ⟨stripAlpha_positive,by rw [hEq,stripAlpha_solve],?_⟩
  intro a ha hA
  apply evenDisp_strictMonoOn.injOn ha stripAlpha_positive
  rw [←hEq,hA,stripAlpha_solve]

theorem steklov_original_any_diameter_placement
    (K : ℕ→ActualPlanarConvexBody) (F : ℕ→Plane≃ₜ Plane) (B : ℕ→DiameterAlignedBody)
    (hDiam : ∀ n,Metric.diam (K n).carrier=1)
    (hMap : ∀ n,(B n).carrier=F n '' (K n).carrier)
    (hDist : ∀ n x y,dist (F n x) (F n y)=dist x y)
    (hRate : Tendsto (fun n : ℕ=>steklovPhysicalEigenvalue (K n).carrier n/(n:ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    Tendsto (fun n : ℕ=>hausdorffDist (B n).carrier actualDiameterSegment) atTop (𝓝 0) ∧
    (∀ e : ℝ,0<e → e<1/2 → ∀ d : ℝ,0<d →
      ∀ᶠ n : ℕ in atTop,∀ x∈Icc e (1-e),|(n:ℝ)*(B n).width x-2*stripAlpha/Real.pi|<d) ∧
    Tendsto (fun n : ℕ=>(n:ℝ)*(B n).actualMaximumWidth) atTop (𝓝 (2*stripAlpha/Real.pi)) ∧
    Tendsto (fun n : ℕ=>(n:ℝ)*((volume:Measure Plane) (B n).carrier).toReal) atTop (𝓝 (2*stripAlpha/Real.pi)) := by
  apply steklov_original_saturated_geometry
  have H (n : ℕ) : steklovActualEigenvalue (B n) n=steklovPhysicalEigenvalue (K n).carrier n := by
    have H:=steklov_physical_similarity_covariance (K n) (B n) (F n) (hMap n)
      (fun x y=>by rw [hDiam n,div_one];exact hDist n x y) n
    rwa [hDiam n,one_mul] at H
  simpa only [H] using hRate

#print axioms steklov_original_alpha_exact
#print axioms steklov_original_any_diameter_placement
#print axioms steklov_original_diameter_product_limit
#print axioms steklov_original_nondegenerate_limsup
end SharpSteklov
