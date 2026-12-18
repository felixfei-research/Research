import WilsonOneDim
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace WilsonUpper
open Set MeasureTheory ProbabilityTheory intervalIntegral
open scoped ENNReal

def angleVolume : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)

def angleZ (β : ℝ) : ℝ := ∫ t in (-Real.pi)..Real.pi, vonMisesWeight β t

def angleWeightNN (β t : ℝ) : NNReal := (vonMisesWeight β t).toNNReal

def angleLaw (β : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (angleZ β))⁻¹ • angleVolume.withDensity (fun t => (angleWeightNN β t : ℝ≥0∞))

theorem angleWeight_cont (β : ℝ) : Continuous (vonMisesWeight β) := by
  unfold vonMisesWeight
  fun_prop

theorem angleZ_pos (β : ℝ) : 0 < angleZ β := by
  have hR : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h (t : ℝ) : Real.exp (-|β|) ≤ vonMisesWeight β t := by
    unfold vonMisesWeight
    apply Real.exp_le_exp.mpr
    have hA : |β*Real.cos t| ≤ |β| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg β)
    exact (abs_le.mp hA).1
  have lower : (∫ t in (-Real.pi)..Real.pi, Real.exp (-|β|)) ≤ angleZ β :=
    intervalIntegral.integral_mono_on hR intervalIntegral.intervalIntegrable_const
      ((angleWeight_cont β).intervalIntegrable _ _) (fun t _ => h t)
  rw [intervalIntegral.integral_const,smul_eq_mul] at lower
  exact (mul_pos (by linarith [Real.pi_pos]) (Real.exp_pos _)).trans_le lower

theorem angleLaw_isProbability (β : ℝ) : IsProbabilityMeasure (angleLaw β) := by
  refine ⟨?_⟩
  have hR : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hI : Integrable (vonMisesWeight β) angleVolume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      ((angleWeight_cont β).intervalIntegrable _ _)
  have hM : (∫⁻ t, (angleWeightNN β t : ℝ≥0∞) ∂angleVolume) =
      ENNReal.ofReal (angleZ β) := by
    rw [angleZ,intervalIntegral.integral_of_le hR]
    change _ = ENNReal.ofReal (∫ t, vonMisesWeight β t ∂angleVolume)
    rw [
      ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le))]
    congr
  unfold angleLaw
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hM]
  change (ENNReal.ofReal (angleZ β))⁻¹ * ENNReal.ofReal (angleZ β) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (angleZ_pos β)).ne' ENNReal.ofReal_ne_top

theorem angleLaw_integral (β : ℝ) (g : ℝ → ℝ) :
    (∫ t, g t ∂angleLaw β) =
      (angleZ β)⁻¹*(∫ t in (-Real.pi)..Real.pi, vonMisesWeight β t*g t) := by
  have hm : Measurable (angleWeightNN β) :=
    measurable_real_toNNReal.comp (angleWeight_cont β).measurable
  unfold angleLaw
  rw [MeasureTheory.integral_smul_measure,integral_withDensity_eq_integral_smul hm,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (angleZ_pos β).le,smul_eq_mul]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  change (angleZ β)⁻¹ * (∫ x, ↑(angleWeightNN β x)*g x ∂angleVolume) = _
  have h (t : ℝ) : 0 ≤ vonMisesWeight β t := (Real.exp_pos _).le
  simp only [angleWeightNN,Real.coe_toNNReal _ (h _)]
  rfl

theorem vonMises_poincare (β : ℝ) (hβ : 0 ≤ β) (f df : ℝ → ℝ) (hdf : Continuous df)
    (hF : ∀ t, HasDerivAt f (df t) t) :
    variance f (angleLaw β) ≤ (Real.pi^2/2)*(∫ t, (df t)^2 ∂angleLaw β) := by
  letI : IsProbabilityMeasure (angleLaw β) := angleLaw_isProbability β
  let g := fun x => f x - f 0
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  have hg : AEStronglyMeasurable g (angleLaw β) :=
    (hcont.sub continuous_const).aestronglyMeasurable
  have hv : variance g (angleLaw β) = variance f (angleLaw β) := by
    simpa [g,sub_eq_add_neg] using (variance_add_const (μ := angleLaw β)
      (X := f) hcont.aestronglyMeasurable (-(f 0)))
  rw [← hv]
  refine (variance_le_expectation_sq hg).trans ?_
  rw [angleLaw_integral,angleLaw_integral]
  have H := mul_le_mul_of_nonneg_left (vonMises_anchor β hβ f df hdf hF)
    (inv_nonneg.mpr (angleZ_pos β).le)
  change (angleZ β)⁻¹*(∫ t in (-Real.pi)..Real.pi, vonMisesWeight β t*(f t-f 0)^2) ≤ _
  exact H.trans_eq (by ring)

#print axioms vonMises_poincare
end WilsonUpper
end
