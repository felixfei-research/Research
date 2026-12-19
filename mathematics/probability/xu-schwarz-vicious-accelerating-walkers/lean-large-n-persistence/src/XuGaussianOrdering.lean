import XuOrderedVolume
import Mathlib.Probability.Distributions.Gaussian.Real
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace XuLargeN

theorem gaussianReal_dominated (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal a v ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) • (volume : Measure ℝ) := by
  intro s
  rw [gaussianReal_apply _ hv,Measure.smul_apply]
  calc
    _ ≤ ∫⁻ x in s, ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹) := by
      apply lintegral_mono
      intro x
      unfold gaussianPDF gaussianPDFReal
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_of_le_one_right (by positivity)
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; rfl

theorem finite_product_measure_mono {l : ℕ} (μ ν : Fin l → Measure ℝ)
    (hm : ∀ i, μ i ≤ ν i) : Measure.pi μ ≤ Measure.pi ν := by
  have h : OuterMeasure.pi (fun i => (μ i).toOuterMeasure) ≤
      OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s hs
    refine (OuterMeasure.pi_pi_le _ _).trans ?_
    exact Finset.prod_le_prod' (fun i _ => hm i (s i))
  rw [Measure.pi, Measure.pi]
  refine Measure.le_iff.mpr (fun s hs => ?_)
  rw [toMeasure_apply _ _ hs, toMeasure_apply _ _ hs]
  exact h s

theorem scaled_product_volume (l : ℕ) {K : ℝ≥0∞} (hK : K ≠ ∞) :
    Measure.pi (fun _ : Fin l => K • (volume : Measure ℝ)) =
      K^l • (volume : Measure (Fin l → ℝ)) := by
  lift K to ℝ≥0 using hK
  letI : SigmaFinite ((↑K : ℝ≥0∞) • (volume : Measure ℝ)) := by
    rw [← ENNReal.smul_def]; infer_instance
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, volume_pi_pi]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]
  simp

theorem ordered_independent_gaussian {l : ℕ} (a : Fin l → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (R : ℝ) :
    (l.factorial : ℝ≥0∞) * Measure.pi (fun i => gaussianReal (a i) v)
        (orderedBox R (Equiv.refl (Fin l))) ≤
      (ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)*ENNReal.ofReal (2*R))^l := by
  let K := ENNReal.ofReal ((Real.sqrt (2*Real.pi*v))⁻¹)
  have h := finite_product_measure_mono
    (fun i => gaussianReal (a i) v) (fun _ => K • (volume : Measure ℝ))
    (fun i => gaussianReal_dominated (a i) hv) (orderedBox R (Equiv.refl (Fin l)))
  rw [scaled_product_volume l (show K ≠ ∞ from ENNReal.ofReal_ne_top), Measure.smul_apply, smul_eq_mul] at h
  change _ ≤ (K*_)^l
  rw [mul_pow]
  calc
    _ ≤ (l.factorial : ℝ≥0∞) * (K^l * volume (orderedBox R (Equiv.refl (Fin l)))) :=
      mul_le_mul_left' h _
    _ = K^l * ((l.factorial : ℝ≥0∞) * volume (orderedBox R (Equiv.refl (Fin l)))) := by ac_rfl
    _ ≤ _ := mul_le_mul_left' (orderedBox_factorial_volume_bound l R) _

end XuLargeN
