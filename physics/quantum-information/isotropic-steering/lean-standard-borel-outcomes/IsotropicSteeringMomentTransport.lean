import IsotropicSteeringWeakCompactDraft
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory
open scoped ENNReal
namespace IsotropicBorel

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem map_weighted (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs]
  rw [← lintegral_indicator hs,← lintegral_indicator (hf hs)]
  rw [lintegral_map (hw.indicator hs) hf]
  congr 1

noncomputable def labelMoment (w : X → ℝ≥0∞) (ν : Measure (X × Y)) : Measure Y :=
  (ν.withDensity fun x => w x.1).map Prod.snd

theorem labelMoment_map (w : X → ℝ≥0∞) (hw : Measurable w)
    (ν : Measure (X × Y)) {f : Y → Z} (hf : Measurable f) :
    labelMoment w (ν.map fun p => (p.1,f p.2)) = (labelMoment w ν).map f := by
  let a : X × Y → X × Z := fun p => (p.1,f p.2)
  have ha : Measurable a := measurable_fst.prodMk (hf.comp measurable_snd)
  unfold labelMoment
  change ((ν.map a).withDensity (w ∘ Prod.fst)).map Prod.snd =
    ((ν.withDensity (w ∘ Prod.fst)).map Prod.snd).map f
  rw [← map_weighted ν ha (hw.comp measurable_fst)]
  rw [Measure.map_map measurable_snd ha,Measure.map_map hf measurable_snd]
  rfl

#print axioms map_weighted
#print axioms labelMoment_map
end IsotropicBorel
