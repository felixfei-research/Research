import GarriguePotentialTranslate
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E Y H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ] (ν:Measure Y) [SigmaFinite ν]

theorem product_slice_compact (u:Y×E→H) (hc:HasCompactSupport u) (y:Y) :
    HasCompactSupport (fun x:E=>u (y,x)) := by
  let f : E→Y×E := fun x=>(y,x)
  have hi : Isometry f := by
    intro x z
    simp [f,Prod.edist_eq]
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hc.comp_isClosedEmbedding hi.isClosedEmbedding

theorem product_slice_fderiv (u:Y×E→H) (hu:ContDiff ℝ 1 u) (y:Y) (x:E) :
    fderiv ℝ (fun z:E=>u (y,z)) x =
      (fderiv ℝ u (y,x)).comp (ContinuousLinearMap.inr ℝ Y E) := by
  have h : HasFDerivAt (fun z:E=>(y,z)) (ContinuousLinearMap.inr ℝ Y E) x := by
    convert (hasFDerivAt_const y x).prodMk (hasFDerivAt_id x) using 1
  exact ((hu.differentiable le_rfl).differentiableAt.hasFDerivAt.comp x h).fderiv

theorem smooth_potential_product_slice {w:E→ℝ≥0∞} (hw:Measurable w) {C:ℝ≥0∞}
    (h : SmoothPotentialBound (H:=H) μ w C) (a:Y→E) (ha:Measurable a)
    (u:Y×E→H) (hu:ContDiff ℝ 1 u) (hc:HasCompactSupport u) :
    (∫⁻ z,w (z.2-a z.1)*‖u z‖ₑ^(2:ℝ) ∂ν.prod μ) ≤
      C*((∫⁻ z,‖u z‖ₑ^(2:ℝ) ∂ν.prod μ)+
      (∫⁻ z,‖(fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ Y E)‖ₑ^(2:ℝ) ∂ν.prod μ)) := by
  let D : Y×E → (E→L[ℝ] H) := fun z=>(fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ Y E)
  have hD : Continuous D := (((ContinuousLinearMap.compL ℝ E (Y×E) H).flip (ContinuousLinearMap.inr ℝ Y E)).continuous).comp
    (hu.continuous_fderiv (by norm_num))
  have hf : Measurable (fun z:Y×E=>w (z.2-a z.1)*‖u z‖ₑ^(2:ℝ)) :=
    (hw.comp (measurable_snd.sub (ha.comp measurable_fst))).mul (hu.continuous.enorm.measurable.pow_const _)
  have hU : Measurable (fun z:Y×E=>‖u z‖ₑ^(2:ℝ)) := hu.continuous.enorm.measurable.pow_const _
  have hDD : Measurable (fun z:Y×E=>‖D z‖ₑ^(2:ℝ)) := hD.enorm.measurable.pow_const _
  change _ ≤ C*((∫⁻ z,‖u z‖ₑ^(2:ℝ) ∂ν.prod μ)+(∫⁻ z,‖D z‖ₑ^(2:ℝ) ∂ν.prod μ))
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hU.aemeasurable,lintegral_prod _ hDD.aemeasurable,
    ← lintegral_add_left (hU.lintegral_prod_right), ← lintegral_const_mul'' _ ((hU.lintegral_prod_right).add (hDD.lintegral_prod_right)).aemeasurable]
  apply lintegral_mono
  intro y
  have hy : ContDiff ℝ 1 (fun x:E=>u (y,x)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hh := smoothPotentialBound_translate μ h (a y) _ hy (product_slice_compact u hc y)
  simpa only [product_slice_fderiv u hu y,D] using hh

#print axioms product_slice_compact
#print axioms product_slice_fderiv
#print axioms smooth_potential_product_slice
end GarrigueFull
