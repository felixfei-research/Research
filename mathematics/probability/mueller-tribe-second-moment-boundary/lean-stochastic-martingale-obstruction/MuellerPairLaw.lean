import MuellerCompactEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The actual second-moment law is the mixture of the sample's product measure,
not a freely chosen pair measure. -/
def physicalPairLaw (μ : Measure Ω) (u : Ω → Measure X) : Measure (X × X) :=
  μ.bind (fun w => (u w).prod (u w))

theorem physicalPairLaw_lintegral (μ : Measure Ω) (u : Ω → Measure X)
    (hu : Measurable fun w => (u w).prod (u w)) (f : X × X → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f z ∂physicalPairLaw μ u) =
      ∫⁻ w, ∫⁻ z, f z ∂(u w).prod (u w) ∂μ :=
  Measure.lintegral_bind hu.aemeasurable hf.aemeasurable

theorem physicalPairLaw_rectangle (μ : Measure Ω) (u : Ω → Measure X)
    (hu : Measurable fun w => (u w).prod (u w))
    [∀ w, SFinite (u w)] (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    physicalPairLaw μ u (A ×ˢ B) = ∫⁻ w, u w A * u w B ∂μ := by
  rw [physicalPairLaw, Measure.bind_apply (hA.prod hB) hu.aemeasurable]
  apply lintegral_congr
  intro w
  exact Measure.prod_prod _ _

theorem physicalPairLaw_tensor_nonneg (μ : Measure Ω) (u : Ω → Measure X)
    (hu : Measurable fun w => (u w).prod (u w))
    [∀ w, SFinite (u w)] (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, f z.1 * g z.2 ∂physicalPairLaw μ u) =
      ∫⁻ w, (∫⁻ x, f x ∂u w) * (∫⁻ x, g x ∂u w) ∂μ := by
  have h := physicalPairLaw_lintegral μ u hu (fun z => f z.1 * g z.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))
  rw [h]
  congr 1
  funext w
  exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable

theorem mixture_integral_real (μ : Measure Ω) {Y : Type*} [MeasurableSpace Y]
    (ν : Ω → Measure Y) (hν : Measurable ν)
    (f : Y → ℝ) (hf : Measurable f) (hi : Integrable f (μ.bind ν)) :
    (∫ y, f y ∂μ.bind ν) = ∫ w, ∫ y, f y ∂ν w ∂μ := by
  let fp : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (f y)
  let fm : Y → ℝ≥0∞ := fun y => ENNReal.ofReal (-f y)
  let p : Ω → ℝ≥0∞ := fun w => ∫⁻ y, fp y ∂ν w
  let m : Ω → ℝ≥0∞ := fun w => ∫⁻ y, fm y ∂ν w
  have hp : Measurable fp := hf.ennreal_ofReal
  have hm : Measurable fm := hf.neg.ennreal_ofReal
  have hP : Measurable p := (Measure.measurable_lintegral hp).comp hν
  have hM : Measurable m := (Measure.measurable_lintegral hm).comp hν
  have iN : (∫⁻ y, ‖f y‖ₑ ∂μ.bind ν) < ⊤ := hi.2
  have hNorm : Measurable (fun y => ‖f y‖ₑ) := hf.enorm
  rw [Measure.lintegral_bind hν.aemeasurable hNorm.aemeasurable] at iN
  have cp : (∫⁻ w, p w ∂μ) < ⊤ := by
    apply lt_of_le_of_lt _ iN
    exact lintegral_mono fun w => lintegral_ofReal_le_lintegral_enorm f
  have cm : (∫⁻ w, m w ∂μ) < ⊤ := by
    apply lt_of_le_of_lt _ iN
    apply lintegral_mono
    intro w
    simpa only [m,fm,Pi.neg_apply,enorm_neg] using (lintegral_ofReal_le_lintegral_enorm (μ := ν w) (-f))
  have iP : Integrable (fun w => (p w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hP.aemeasurable cp.ne
  have iM : Integrable (fun w => (m w).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hM.aemeasurable cm.ne
  have hAE : ∀ᵐ w ∂μ, Integrable f (ν w) := by
    filter_upwards [ae_lt_top ((Measure.measurable_lintegral hNorm).comp hν) iN.ne] with w hw
    exact ⟨hf.aestronglyMeasurable,hw⟩
  calc
    (∫ y, f y ∂μ.bind ν) = (∫⁻ w,p w ∂μ).toReal - (∫⁻ w,m w ∂μ).toReal := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
      exact congrArg₂ (· - ·)
        (congrArg ENNReal.toReal (Measure.lintegral_bind hν.aemeasurable hp.aemeasurable))
        (congrArg ENNReal.toReal (Measure.lintegral_bind hν.aemeasurable hm.aemeasurable))
    _ = ∫ w, (p w).toReal - (m w).toReal ∂μ := by
      rw [integral_sub iP iM,integral_toReal hP.aemeasurable (ae_lt_top hP cp.ne),
        integral_toReal hM.aemeasurable (ae_lt_top hM cm.ne)]
    _ = ∫ w, ∫ y,f y ∂ν w ∂μ := by
      apply integral_congr_ae
      filter_upwards [hAE] with w hw
      exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw).symm

theorem pair_rectangle_finite_from_cutoff_square
    (μ : Measure Ω) (u : Ω → Measure X) [∀ w, SFinite (u w)]
    (hu : Measurable fun w => (u w).prod (u w)) (K : Set X) (hK : MeasurableSet K)
    (a : Ω → ℝ) (ha : Integrable (fun w => a w ^ 2) μ)
    (hCut : ∀ᵐ w ∂μ, u w K ≤ ENNReal.ofReal (a w)) :
    physicalPairLaw μ u (K ×ˢ K) < ⊤ := by
  rw [physicalPairLaw_rectangle μ u hu K K hK hK]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (a w ^ 2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hCut] with w hw
      calc
        _ ≤ ENNReal.ofReal (a w) * ENNReal.ofReal (a w) := mul_le_mul' hw hw
        _ ≤ ENNReal.ofReal (a w ^ 2) := by
          by_cases hw' : 0 ≤ a w
          · rw [← ENNReal.ofReal_mul hw', pow_two]
          · simp [ENNReal.ofReal_eq_zero.2 (le_of_not_ge hw')]
    _ < ⊤ := lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) ha.2

#print axioms mixture_integral_real
#print axioms physicalPairLaw_rectangle
#print axioms physicalPairLaw_tensor_nonneg
end
end MuellerMartingale
