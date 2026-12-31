import SemidiskCurveDensityAE
noncomputable section
open Set Filter MeasureTheory Metric SharpSteklov
open scoped NNReal ENNReal Topology
namespace SemidiskPhysical

theorem curve_pullback_map_inverse {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ}
    (hI:IsCompact I) (hγ:ContinuousOn γ I) (hχ:Measurable χ) (hγm:Measurable γ)
    (hinv:∀ x∈I,χ (γ x)=x) :
    Measure.map γ (curveSurfacePullback γ χ I)=(Measure.hausdorffMeasure 1).restrict (γ '' I) := by
  rw [curveSurfacePullback,Measure.map_map hγm hχ]
  let μ:Measure Plane:=(Measure.hausdorffMeasure 1).restrict (γ '' I)
  have hS:MeasurableSet (γ '' I):=(hI.image_of_continuousOn hγ).measurableSet
  have he:γ ∘ χ =ᵐ[μ] id:=by
    filter_upwards [ae_restrict_mem (μ:=Measure.hausdorffMeasure 1) hS] with z hz
    obtain ⟨x,hx,rfl⟩:=hz
    simp only [Function.comp_apply,hinv x hx,id_eq]
  rw [Measure.map_congr he,Measure.map_id]

theorem curve_pullback_integral {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ} {A:NNReal}
    (hI:IsCompact I) (hγ:LipschitzOnWith A γ I) (hχ:Measurable χ) (hγm:Measurable γ)
    (hinv:∀ x∈I,χ (γ x)=x) (f:Plane→ℝ) (hf:Measurable f) :
    (∫ z in γ '' I,f z ∂Measure.hausdorffMeasure 1)=
    ∫ t,((curveSurfacePullback γ χ I).rnDeriv volume t).toReal*f (γ t) := by
  let ρ:=curveSurfacePullback γ χ I
  letI:IsFiniteMeasure ρ:=curve_measure_finite hI hγ hχ hinv
  have hac:ρ≪volume:=Measure.absolutelyContinuous_of_le_smul
    ((curveSurfacePullback_upper hI hγ hχ hinv).trans (by
      apply Measure.le_iff.2
      intro S hS
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_left' (Measure.restrict_le_self S) _))
  rw [←curve_pullback_map_inverse hI hγ.continuousOn hχ hγm hinv,integral_map hγm.aemeasurable hf.aestronglyMeasurable]
  exact (integral_rnDeriv_smul (f:=f∘γ) hac).symm

theorem curve_pullback_integrable {γ:ℝ→Plane} {χ:Plane→ℝ} {I:Set ℝ} {A:NNReal}
    (hI:IsCompact I) (hγ:LipschitzOnWith A γ I) (hχ:Measurable χ) (hγm:Measurable γ)
    (hinv:∀ x∈I,χ (γ x)=x) (f:Plane→ℝ) (hf:Measurable f)
    (hfi:IntegrableOn f (γ '' I) (Measure.hausdorffMeasure 1)) :
    Integrable (fun t=>((curveSurfacePullback γ χ I).rnDeriv volume t).toReal*f (γ t)) volume := by
  let ρ:=curveSurfacePullback γ χ I
  letI:IsFiniteMeasure ρ:=curve_measure_finite hI hγ hχ hinv
  have hac:ρ≪volume:=Measure.absolutelyContinuous_of_le_smul
    ((curveSurfacePullback_upper hI hγ hχ hinv).trans (by
      apply Measure.le_iff.2
      intro S hS
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_left' (Measure.restrict_le_self S) _))
  have H:Integrable f (Measure.map γ ρ):=by
    rwa [curve_pullback_map_inverse hI hγ.continuousOn hχ hγm hinv]
  have H2:Integrable (f∘γ) ρ:=(integrable_map_measure hf.aestronglyMeasurable hγm.aemeasurable).1 H
  exact (integrable_rnDeriv_smul_iff (f:=f∘γ) hac).2 H2

#print axioms curve_pullback_map_inverse
#print axioms curve_pullback_integral
#print axioms curve_pullback_integrable
end SemidiskPhysical
