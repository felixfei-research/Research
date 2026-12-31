import SteklovRadialChartLip

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- Reverse domination for a Lipschitz inverse. This retains true
Hausdorff-one measure in both coercivity and the boundary form. -/
theorem steklov_chart_inverse_measure_dom {γ : ℝ→E} {ψ : E→ℝ}
    {I : Set ℝ} {C D : ℝ≥0} (hI : IsCompact I)
    (hγ : LipschitzOnWith C γ I)
    (hψ : LipschitzOnWith D ψ (γ '' I))
    (hInv : ∀ t∈I,ψ (γ t)=t) :
    volume.restrict I ≤ (D:ℝ≥0∞) •
      Measure.map ψ ((Measure.hausdorffMeasure (X:=E) 1).restrict (γ '' I)) := by
  have hImg : IsCompact (γ '' I) := hI.image_of_continuousOn hγ.continuousOn
  have hMeas : AEMeasurable ψ ((Measure.hausdorffMeasure (X:=E) 1).restrict (γ '' I)) := hψ.continuousOn.aemeasurable hImg.measurableSet
  apply Measure.le_iff.2
  intro s hs
  rw [Measure.restrict_apply hs,Measure.smul_apply,Measure.map_apply_of_aemeasurable hMeas hs,
    Measure.restrict_apply₀' hImg.measurableSet.nullMeasurableSet]
  have he : s∩I = ψ '' (ψ ⁻¹' s∩γ '' I) := by
    ext t
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨γ t,⟨by simpa [hInv t ht] using hs,mem_image_of_mem γ ht⟩,hInv t ht⟩
    · rintro ⟨z,⟨hs,⟨t,ht,rfl⟩⟩,rfl⟩
      exact ⟨hs,by simpa only [hInv t ht] using ht⟩
  have H := (hψ.mono (inter_subset_right : ψ ⁻¹' s∩γ '' I ⊆ γ '' I)).hausdorffMeasure_image_le
    (d:=(1:ℝ)) zero_le_one
  rw [← he,ENNReal.rpow_one,hausdorffMeasure_real] at H
  exact H

#print axioms steklov_chart_inverse_measure_dom
end SharpSteklov
