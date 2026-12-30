import IwaniecActualEuclideanFourierPairing
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
open MeasureTheory Complex Real
open scoped FourierTransform RealInnerProductSpace ComplexConjugate BigOperators
namespace IwaniecMartin
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem actual_fourier_scalar_norm_square (f : V → ℂ)
    (hf : Integrable f) (hcf : Continuous f) (hFf : Integrable (𝓕 f)) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have h := actual_fourier_integrable_parseval f f hf hf hcf hFf
  simp_rw [Complex.mul_conj'] at h
  simp only [← Complex.ofReal_pow] at h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℂ ι

theorem actual_fourier_proj (f : V → E) (hf : Integrable f) (j : ι) (x : V) :
    (𝓕 f x) j = 𝓕 (fun y => f y j) x := by
  rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq]
  let A : E →L[ℂ] ℂ := EuclideanSpace.proj j
  have hI : Integrable (fun y => 𝐞 (-inner ℝ y x) • f y) :=
    (Real.fourierIntegral_convergent_iff x).2 hf
  change A (∫ y, 𝐞 (-inner ℝ y x) • f y) = _
  rw [← A.integral_comp_comm hI]
  rfl

theorem actual_fourier_vector_norm_square (f : V → E)
    (hf : Integrable f) (hcf : Continuous f) (hFf : Integrable (𝓕 f))
    (h2 : MemLp f 2) (hF2 : MemLp (𝓕 f) 2) :
    (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have hcoord (j : ι) : (∫ x, ‖𝓕 f x j‖^2) = ∫ x, ‖f x j‖^2 := by
    let A : E →L[ℂ] ℂ := EuclideanSpace.proj j
    have hf' : Integrable (fun x=>f x j) := A.integrable_comp hf
    have hF' : Integrable (𝓕 (fun x=>f x j)) := by
      have h := A.integrable_comp hFf
      change Integrable (fun x=>𝓕 f x j) at h
      simpa only [actual_fourier_proj f hf j] using h
    have h := actual_fourier_scalar_norm_square (fun x=>f x j) hf' (A.continuous.comp hcf) hF'
    simpa only [actual_fourier_proj f hf j] using h
  have hsq (z : E) : ‖z‖^2=∑ j,‖z j‖^2 := EuclideanSpace.norm_sq_eq z
  have ht (g : V→E) (hg : MemLp g 2) (j : ι) : Integrable (fun x=>‖g x j‖^2) := by
    let A : E →L[ℂ] ℂ := EuclideanSpace.proj j
    have h := A.comp_memLp' hg
    exact h.integrable_norm_pow (by decide)
  simp_rw [hsq]
  rw [integral_finset_sum _ (fun j _=>ht _ hF2 j),integral_finset_sum _ (fun j _=>ht _ h2 j)]
  exact Finset.sum_congr rfl (fun j _=>hcoord j)

#print axioms IwaniecMartin.actual_fourier_scalar_norm_square
#print axioms IwaniecMartin.actual_fourier_proj
#print axioms IwaniecMartin.actual_fourier_vector_norm_square
end IwaniecMartin
