import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Euclidean Fourier Plancherel pairing on the actual integrable inversion
core. The Schwartz core will be a specialization, not an input. -/
noncomputable section
open MeasureTheory Complex Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma actual_fourier_conjugate_inv (f : V → ℂ) (x : V) :
    𝓕 (fun y => conj (f y)) x = conj (𝓕⁻ f x) := by
  rw [Real.fourierIntegral_eq', Real.fourierIntegralInv_eq', ← integral_conj]
  congr 1
  funext y
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 2
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem actual_fourier_scalar_pairing (f g : V → ℂ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, (𝓕 f x) * g x) = ∫ x, f x * (𝓕 g x) := by
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext x y
    exact real_inner_comm _ _
  simpa only [Real.fourierIntegral, smul_eq_mul, hflip] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ V) Real.continuous_fourierChar continuous_inner hf hg)

theorem actual_fourier_integrable_parseval (f g : V → ℂ)
    (hf : Integrable f) (hg : Integrable g) (hcg : Continuous g)
    (hFg : Integrable (𝓕 g)) :
    (∫ x, (𝓕 f x) * conj (𝓕 g x)) = ∫ x, f x * conj (g x) := by
  have hconj : Integrable (fun x => conj (𝓕 g x)) :=
    ((RCLike.conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ).integrable_comp_iff).2 hFg
  rw [actual_fourier_scalar_pairing _ _ hf hconj]
  congr 1
  funext x
  rw [actual_fourier_conjugate_inv]
  exact congrArg (fun z : ℂ => f x * conj z) (congrFun (hcg.fourier_inversion hg hFg) x)

#print axioms IwaniecMartin.actual_fourier_conjugate_inv
#print axioms IwaniecMartin.actual_fourier_scalar_pairing
#print axioms IwaniecMartin.actual_fourier_integrable_parseval
end IwaniecMartin
