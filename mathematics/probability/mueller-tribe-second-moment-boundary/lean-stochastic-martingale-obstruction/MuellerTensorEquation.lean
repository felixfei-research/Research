import MuellerExpectedIto
import MuellerPairLaw
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace MuellerMartingale
noncomputable section

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

def tensorTest (f g : X → ℝ) (z : X × X) := f z.1 * g z.2

theorem physicalPairLaw_tensor_real (μ : Measure Ω) (u : Ω → Measure X)
    [∀ w,SFinite (u w)] (hu : Measurable fun w => (u w).prod (u w))
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (tensorTest f g) (physicalPairLaw μ u)) :
    (∫ z, tensorTest f g z ∂physicalPairLaw μ u) =
      ∫ w, (∫ x,f x ∂u w)*(∫ y,g y ∂u w) ∂μ := by
  have hF : Measurable (tensorTest f g) := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [physicalPairLaw] at hi ⊢
  rw [mixture_integral_real μ _ hu _ hF hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => integral_prod_mul f g

theorem physicalPairLaw_read_signed_source (μ : Measure Ω) (u : Ω → Measure X)
    (hu : Measurable fun w => (u w).prod (u w)) (V : X × X → ℝ≥0∞)
    (hV : Measurable V) (F : X × X → ℝ) (hF : Measurable F)
    (hi : Integrable F ((physicalPairLaw μ u).withDensity V)) :
    (∫ z,F z ∂(physicalPairLaw μ u).withDensity V) =
      ∫ w, ∫ z,F z ∂((u w).prod (u w)).withDensity V ∂μ := by
  have hν : Measurable fun w => ((u w).prod (u w)).withDensity V := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
    exact (Measure.measurable_lintegral (hV.indicator hs)).comp hu
  have he : (physicalPairLaw μ u).withDensity V =
      μ.bind (fun w => ((u w).prod (u w)).withDensity V) := by
    apply Measure.ext
    intro s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.bind_apply hs hν.aemeasurable]
    rw [physicalPairLaw_lintegral μ u hu _ (hV.indicator hs)]
    simp_rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [he] at hi ⊢
  exact mixture_integral_real μ _ hν F hF hi

/-- Tensor-test equation with the actual product-mixture law and singular source.
Pathwise product stochastic calculus is input; no averaged moment equation is input. -/
theorem actual_pair_tensor_equation
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ) (hT : 0 ≤ T)
    (u : ℝ → Ω → Measure X) (u₀ : Measure X)
    [∀ t w, SFinite (u t w)] [SFinite u₀]
    (hu : ∀ t, Measurable fun w => (u t w).prod (u t w))
    (f g df dg : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hdf : Measurable df) (hdg : Measurable dg)
    (V : X × X → ℝ≥0∞) (hV : Measurable V)
    (A B : ScalarTest μ T) (P : ProductItoData μ T A B)
    (h₀f : A.m₀ = ∫ x,f x ∂u₀) (h₀g : B.m₀ = ∫ x,g x ∂u₀)
    (hObsA : ∀ t w, A.obs w t = ∫ x,f x ∂u t w)
    (hObsB : ∀ t w, B.obs w t = ∫ x,g x ∂u t w)
    (hDriftA : ∀ t w, A.drift w t = ∫ x,df x ∂u t w)
    (hDriftB : ∀ t w, B.drift w t = ∫ x,dg x ∂u t w)
    (hBracket : ∀ t w, P.cross w t = ∫ z, tensorTest f g z ∂((u t w).prod (u t w)).withDensity V)
    (t : ℝ) (ht : t ∈ Icc 0 T)
    (hCross : Integrable (Function.uncurry P.cross) (μ.prod (timeMeasure t)))
    (hTest : Integrable (tensorTest f g) (physicalPairLaw μ (u t)))
    (hTests : ∀ᵐ s ∂timeMeasure t,
       Integrable (tensorTest df g) (physicalPairLaw μ (u s)) ∧
       Integrable (tensorTest f dg) (physicalPairLaw μ (u s)) ∧
       Integrable (tensorTest f g) ((physicalPairLaw μ (u s)).withDensity V)) :
    (∫ z,tensorTest f g z ∂physicalPairLaw μ (u t)) =
      (∫ z,tensorTest f g z ∂u₀.prod u₀) +
      ∫ s, (1/2)*((∫ z,tensorTest df g z ∂physicalPairLaw μ (u s)) +
        (∫ z,tensorTest f dg z ∂physicalPairLaw μ (u s))) +
        (∫ z,tensorTest f g z ∂(physicalPairLaw μ (u s)).withDensity V) ∂timeMeasure t := by
  have h := actual_expected_product_from_ito A B P hT t ht hCross
  rw [physicalPairLaw_tensor_real μ (u t) (hu t) f g hf hg hTest]
  simp_rw [← hObsA, ← hObsB]
  rw [h]
  have h0prod : (∫ z,tensorTest f g z ∂u₀.prod u₀) = A.m₀*B.m₀ := by
    rw [h₀f,h₀g]
    exact integral_prod_mul f g
  rw [h0prod]
  congr 1
  apply integral_congr_ae
  have hCut : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hSub : μ.prod (timeMeasure t) ≤ μ.prod (timeMeasure T) := by
    unfold timeMeasure
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Subset.rfl hCut) le_rfl
  have iD₁ := integrable_product_of_square (μ.prod (timeMeasure t)) _ _
    A.driftMeas.aestronglyMeasurable B.obsMeas.aestronglyMeasurable
    (A.driftSquareJoint.mono_measure hSub) (B.obs_sq_joint hT ht)
  have iD₂ := integrable_product_of_square (μ.prod (timeMeasure t)) _ _
    A.obsMeas.aestronglyMeasurable B.driftMeas.aestronglyMeasurable
    (A.obs_sq_joint hT ht) (B.driftSquareJoint.mono_measure hSub)
  letI : IsFiniteMeasure (timeMeasure t) := by unfold timeMeasure; infer_instance
  filter_upwards [hTests,iD₁.prod_left_ae,iD₂.prod_left_ae] with s hs hd₁ hd₂
  have hSplit : (∫ w,A.drift w s*B.obs w s+A.obs w s*B.drift w s ∂μ) =
    (∫ w,A.drift w s*B.obs w s ∂μ) + (∫ w,A.obs w s*B.drift w s ∂μ) :=
    integral_add hd₁ hd₂
  rw [hSplit,
    physicalPairLaw_tensor_real μ (u s) (hu s) df g hdf hg hs.1,
    physicalPairLaw_tensor_real μ (u s) (hu s) f dg hf hdg hs.2.1,
    physicalPairLaw_read_signed_source μ (u s) (hu s) V hV (tensorTest f g)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) hs.2.2]
  simp only [hDriftA,hDriftB,hObsA,hObsB,hBracket]

#print axioms actual_pair_tensor_equation
#print axioms physicalPairLaw_tensor_real
#print axioms physicalPairLaw_read_signed_source
end
end MuellerMartingale
