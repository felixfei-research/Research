import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace Complex ComplexConjugate
noncomputable section
namespace MZLine

theorem conj_fourier (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x => conj (f x)) y = conj (𝓕 f (-y)) := by
  simp only [Real.fourierIntegral_eq', smul_eq_mul, ← integral_conj]
  congr with x
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp [map_ofNat]

theorem bilinear_flip (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ y, 𝓕 f y * g y) = ∫ x, f x * 𝓕 g x := by
  simpa [Real.fourierIntegral, smul_eq_mul, real_inner_comm] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg)

theorem parseval_of_integrable_transform (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g)
    (hgFourier : Integrable (𝓕 g)) (hgc : Continuous g) :
    (∫ x, conj (f x) * g x) = ∫ y, conj (𝓕 f y) * (𝓕 g y) := by
  have hconjf : Integrable (fun x => conj (f x)) := by
    exact (Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hf)
  let k := fun y : ℝ => (𝓕 g) (-y)
  have hk : Integrable k := (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hgFourier
  have hkinv : 𝓕 k = g := by
    rw [show k = 𝓕⁻ g from ?_]
    · rw [hgc.fourier_inversion_inv hg hgFourier]
    · ext y; simp [k,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  have hp := bilinear_flip (fun x => conj (f x)) k hconjf hk
  rw [hkinv] at hp
  rw [← hp]
  simp_rw [conj_fourier, k]
  have h := (Measure.measurePreserving_neg volume).integral_comp (Homeomorph.neg ℝ).measurableEmbedding
    (fun y => conj (𝓕 f y) * (𝓕 g y))
  exact h

theorem parseval_sq_integrable (f : ℝ → ℂ) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) (hc : Continuous f) :
    (∫ x, ‖f x‖^2) = ∫ y, ‖𝓕 f y‖^2 := by
  have h := parseval_of_integrable_transform f f hf hf hF hc
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow] at h
  apply Complex.ofReal_injective
  calc
    _ = ∫ x, ((‖f x‖^2:ℝ):ℂ) := (integral_complex_ofReal).symm
    _ = ∫ y, ((‖𝓕 f y‖^2:ℝ):ℂ) := h
    _ = _ := integral_complex_ofReal

#print axioms parseval_of_integrable_transform
end MZLine

#print axioms MZLine.parseval_sq_integrable
