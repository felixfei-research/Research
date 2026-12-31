import SemidiskGraphMetricDensity
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

def curveSurfacePullback (γ:ℝ→Plane) (χ:Plane→ℝ) (I:Set ℝ):Measure ℝ :=
  Measure.map χ ((Measure.hausdorffMeasure 1).restrict (γ '' I))

theorem curveSurfacePullback_apply {γ:ℝ→Plane} {χ:Plane→ℝ} {I S:Set ℝ}
    (hI:IsCompact I) (hγ:ContinuousOn γ I) (hχ:Measurable χ)
    (hinv:∀ x∈I,χ (γ x)=x) (hS:MeasurableSet S) :
    curveSurfacePullback γ χ I S=Measure.hausdorffMeasure 1 (γ '' (I∩S)) := by
  rw [curveSurfacePullback,Measure.map_apply hχ hS,Measure.restrict_apply (hχ hS)]
  congr 1
  ext z
  constructor
  · rintro ⟨hz,⟨x,hx,rfl⟩⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    simpa only [mem_preimage,hinv x hx] using hz
  · rintro ⟨x,⟨hx,hs⟩,rfl⟩
    exact ⟨by simpa only [mem_preimage,hinv x hx] using hs,⟨x,hx,rfl⟩⟩

theorem curveSurfacePullback_upper {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ} {A:NNReal}
    (hI:IsCompact I) (hγ:LipschitzOnWith A γ I) (hχ:Measurable χ)
    (hinv:∀ x∈I,χ (γ x)=x) :
    curveSurfacePullback γ χ I ≤ (A:ℝ≥0∞) • volume.restrict I := by
  apply Measure.le_iff.2
  intro S hS
  rw [curveSurfacePullback_apply hI hγ.continuousOn hχ hinv hS,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hS,inter_comm S I]
  have H:=(hγ.mono (inter_subset_left:I∩S⊆I)).hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
  rwa [ENNReal.rpow_one,hausdorffMeasure_real] at H

theorem curveSurfacePullback_lower {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ} {A:NNReal} {c:ℝ}
    (hI:IsCompact I) (hγ:LipschitzOnWith A γ I) (hχ:Measurable χ)
    (hinv:∀ x∈I,χ (γ x)=x) (hc:0<c)
    (hLower:∀ x∈I,∀ y∈I,c*dist x y≤dist (γ x) (γ y)) :
    ENNReal.ofReal c • volume.restrict I ≤ curveSurfacePullback γ χ I := by
  have hL:LipschitzOnWith (1/c).toNNReal χ (γ '' I) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hinv x hx,hinv y hy,Real.coe_toNNReal _ (show 0≤1/c by positivity),one_div,←div_eq_inv_mul]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hLower x hx y hy)
  apply Measure.le_iff.2
  intro S hS
  rw [curveSurfacePullback_apply hI hγ.continuousOn hχ hinv hS,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hS,inter_comm S I]
  have hsub:γ '' (I∩S)⊆γ '' I:=image_mono inter_subset_left
  have H:=(hL.mono hsub).hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
  have he:χ '' (γ '' (I∩S))=I∩S:=by
    rw [image_image]
    exact (image_congr (fun x hx=>hinv x hx.1)).trans (image_id _)
  rw [he,hausdorffMeasure_real,ENNReal.rpow_one] at H
  have hC : ENNReal.ofReal c≠0:=ENNReal.ofReal_ne_zero_iff.mpr hc
  have H1:((1/c).toNNReal:ℝ≥0∞)=(ENNReal.ofReal c)⁻¹ := by
    change ENNReal.ofReal (1/c)=(ENNReal.ofReal c)⁻¹
    rw [one_div,ENNReal.ofReal_inv_of_pos hc]
  rw [H1] at H
  have HH:=mul_le_mul_left' H (ENNReal.ofReal c)
  rwa [←mul_assoc,ENNReal.mul_inv_cancel hC ENNReal.ofReal_ne_top,one_mul] at HH

#print axioms curveSurfacePullback_apply
#print axioms curveSurfacePullback_upper
#print axioms curveSurfacePullback_lower
end SemidiskPhysical
