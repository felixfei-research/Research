import MuellerTensorEquation
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem bracket_energy_of_actual_self_bracket
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (u : ℝ → Ω → Measure X) (hU : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (V q : X × X → ℝ≥0∞) (hV : Measurable V) (hq : Measurable q)
    (B : Ω → ℝ) (hB : Integrable B μ)
    (hSelf : ∀ᵐ w ∂μ, ENNReal.ofReal (B w) =
       ∫⁻ s, ∫⁻ z, V z * q z ∂(u s w).prod (u s w) ∂timeMeasure T) :
    (∫⁻ s, ∫⁻ z, V z * q z ∂physicalPairLaw μ (u s) ∂timeMeasure T) < ⊤ := by
  let F : Ω × ℝ → ℝ≥0∞ := fun p => ∫⁻ z, V z * q z ∂(u p.2 p.1).prod (u p.2 p.1)
  have hF : Measurable F := (Measure.measurable_lintegral (hV.mul hq)).comp hU
  have hu : ∀ s, Measurable fun w => (u s w).prod (u s w) :=
    fun s => hU.comp (measurable_id.prodMk measurable_const)
  have hInner (s : ℝ) :
      (∫⁻ z,V z*q z ∂physicalPairLaw μ (u s)) = ∫⁻ w,F (w,s) ∂μ :=
    physicalPairLaw_lintegral μ (u s) (hu s) _ (hV.mul hq)
  simp_rw [hInner]
  rw [← lintegral_prod_symm F hF.aemeasurable, lintegral_prod F hF.aemeasurable]
  have hRead : (∫⁻ w,∫⁻ s,F (w,s) ∂timeMeasure T ∂μ) = ∫⁻ w,ENNReal.ofReal (B w) ∂μ :=
    lintegral_congr_ae (hSelf.mono fun _ hx => hx.symm)
  rw [hRead]
  exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm B) hB.2

theorem compact_mixed_bracket_integrable
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ)
    (u : ℝ → Ω → Measure X) (hU : Measurable fun p : Ω × ℝ => (u p.2 p.1).prod (u p.2 p.1))
    (V q : X × X → ℝ≥0∞) (hV : Measurable V) (hq : Measurable q)
    (B : Ω → ℝ) (hB : Integrable B μ)
    (hSelf : ∀ᵐ w ∂μ, ENNReal.ofReal (B w) =
       ∫⁻ s, ∫⁻ z, V z * q z ∂(u s w).prod (u s w) ∂timeMeasure T)
    (F : X × X → ℝ) (hF : Measurable F)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hdom : ∀ z, ‖F z‖ₑ ≤ C*q z) :
    Integrable (fun p : Ω × ℝ => ∫ z,F z ∂((u p.2 p.1).prod (u p.2 p.1)).withDensity V)
      (μ.prod (timeMeasure T)) := by
  let M : Measure (Ω × ℝ) := μ.prod (timeMeasure T)
  let ν : Ω × ℝ → Measure (X × X) := fun p => ((u p.2 p.1).prod (u p.2 p.1)).withDensity V
  let e : Ω × ℝ → ℝ≥0∞ := fun p => ∫⁻ z,V z*q z ∂(u p.2 p.1).prod (u p.2 p.1)
  have he : Measurable e := (Measure.measurable_lintegral (hV.mul hq)).comp hU
  have hν : Measurable ν := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [ν,withDensity_apply _ hs, ← lintegral_indicator hs]
    exact (Measure.measurable_lintegral (hV.indicator hs)).comp hU
  have iE : (∫⁻ p,e p ∂M) < ⊤ := by
    unfold M
    rw [lintegral_prod e he.aemeasurable]
    have hr : (∫⁻ w, ∫⁻ s,e (w,s) ∂timeMeasure T ∂μ) = ∫⁻ w,ENNReal.ofReal (B w) ∂μ :=
      lintegral_congr_ae (hSelf.mono fun _ hx => hx.symm)
    rw [hr]
    exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm B) hB.2
  have hp p : (∫⁻ z, ‖F z‖ₑ ∂ν p) ≤ C*e p := by
    unfold ν e
    rw [lintegral_withDensity_eq_lintegral_mul _ hV hF.enorm,
      ← lintegral_const_mul C (hV.mul hq)]
    apply lintegral_mono
    intro z
    calc
      V z * ‖F z‖ₑ ≤ V z * (C * q z) := mul_le_mul_left' (hdom z) _
      _ = C * (V z * q z) := by ac_rfl
  let G : Ω × ℝ → ℝ := fun p =>
    (∫⁻ z, ENNReal.ofReal (F z) ∂ν p).toReal -
    (∫⁻ z, ENNReal.ofReal (-F z) ∂ν p).toReal
  have hG : Measurable G := by
    exact (((Measure.measurable_lintegral hF.ennreal_ofReal).comp hν).ennreal_toReal).sub
      (((Measure.measurable_lintegral hF.neg.ennreal_ofReal).comp hν).ennreal_toReal)
  have hEq : (fun p => ∫ z,F z ∂ν p) =ᵐ[M] G := by
    filter_upwards [ae_lt_top he iE.ne] with p hp'
    have hi : Integrable F (ν p) := ⟨hF.aestronglyMeasurable,
      (hp p).trans_lt (ENNReal.mul_lt_top hC.lt_top hp')⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  refine ⟨hG.aestronglyMeasurable.congr hEq.symm, ?_⟩
  change (∫⁻ p, ‖∫ z, F z ∂ν p‖ₑ ∂M) < ⊤
  calc
    _ ≤ ∫⁻ p, C*e p ∂M := lintegral_mono fun p =>
      (enorm_integral_le_lintegral_enorm _).trans (hp p)
    _ = C*(∫⁻ p,e p ∂M) := lintegral_const_mul C he
    _ < ⊤ := ENNReal.mul_lt_top hC.lt_top iE

#print axioms compact_mixed_bracket_integrable
#print axioms bracket_energy_of_actual_self_bracket
end
end MuellerMartingale
