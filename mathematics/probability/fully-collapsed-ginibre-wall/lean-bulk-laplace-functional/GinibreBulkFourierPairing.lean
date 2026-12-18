import Mathlib.Analysis.Distribution.FourierSchwartz

open MeasureTheory
open scoped FourierTransform SchwartzMap InnerProductSpace ComplexConjugate Real

namespace GinibreWall

theorem bulk_schwartz_fourier_bilinear (f g : 𝓢(ℝ, ℂ)) :
    (∫ p : ℝ, 𝓕 (⇑f) p * g p) = ∫ x : ℝ, f x * 𝓕 (⇑g) x := by
  simpa [smul_eq_mul] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner f.integrable g.integrable)

theorem bulk_schwartz_conj_fourier (g : ℝ → ℂ) (p : ℝ) :
    𝓕 (fun x => conj (g x)) p = conj (𝓕 g (-p)) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,
    Real.fourierIntegral_real_eq_integral_exp_smul, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]

theorem bulk_schwartz_parseval (f g : 𝓢(ℝ, ℂ)) :
    (∫ p : ℝ, 𝓕 (⇑f) p * conj (𝓕 (⇑g) p)) =
      ∫ x : ℝ, f x * conj (g x) := by
  have hG : Integrable (𝓕 (⇑g)) := (SchwartzMap.fourierTransformCLM ℂ g).integrable
  have hconj : Integrable (fun p => conj (𝓕 (⇑g) p)) := Complex.conjCLE.toContinuousLinearMap.integrable_comp hG
  calc
    _ = ∫ x : ℝ, f x * 𝓕 (fun p => conj (𝓕 (⇑g) p)) x := by
      simpa [smul_eq_mul] using
        (VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner f.integrable hconj)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [bulk_schwartz_conj_fourier, ← Real.fourierIntegralInv_eq_fourierIntegral_neg,
        Continuous.fourier_inversion g.continuous g.integrable hG]

#print axioms bulk_schwartz_parseval

end GinibreWall
