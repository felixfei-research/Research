import GarrigueSmoothLinePotential

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

def SmoothPotentialBound (w:E→ℝ≥0∞) (C:ℝ≥0∞) : Prop :=
  ∀ u:E→H, ContDiff ℝ 1 u → HasCompactSupport u →
    (∫⁻ x,w x*‖u x‖ₑ^(2:ℝ) ∂μ) ≤
      C*((∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ)+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ))

theorem smoothPotentialBound_translate {w:E→ℝ≥0∞} {C:ℝ≥0∞}
    (h : SmoothPotentialBound (H:=H) μ w C) (a:E) :
    SmoothPotentialBound (H:=H) μ (fun x=>w (x-a)) C := by
  intro u hu hc
  let v : E→H := fun y=>u (y+a)
  have ht : ContDiff ℝ 1 (fun y:E=>y+a) := contDiff_id.add contDiff_const
  have hv : ContDiff ℝ 1 v := hu.comp ht
  have hvc : HasCompactSupport v := hc.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding
  have hd y : fderiv ℝ v y = fderiv ℝ u (y+a) := by
    change fderiv ℝ (u ∘ fun y:E=>y+a) y = _
    rw [fderiv_comp y (hu.differentiable le_rfl).differentiableAt (ht.differentiable le_rfl).differentiableAt,
      fderiv_add_const, fderiv_id', ContinuousLinearMap.comp_id]
  have h1 : (∫⁻ x,w (x-a)*‖u x‖ₑ^(2:ℝ) ∂μ) =
      ∫⁻ y,w y*‖v y‖ₑ^(2:ℝ) ∂μ := by
    symm
    convert lintegral_add_right_eq_self (μ:=μ) (fun x=>w (x-a)*‖u x‖ₑ^(2:ℝ)) a using 2
    simp [v]
  have h2 : (∫⁻ y,‖v y‖ₑ^(2:ℝ) ∂μ) = ∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ :=
    lintegral_add_right_eq_self (μ:=μ) (fun x=>‖u x‖ₑ^(2:ℝ)) a
  have h3 : (∫⁻ y,‖fderiv ℝ v y‖ₑ^(2:ℝ) ∂μ) =
      ∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ := by
    simp_rw [hd]
    exact lintegral_add_right_eq_self (μ:=μ) (fun x=>‖fderiv ℝ u x‖ₑ^(2:ℝ)) a
  rw [h1,← h2,← h3]
  exact h v hv hvc

#print axioms smoothPotentialBound_translate
end GarrigueFull
