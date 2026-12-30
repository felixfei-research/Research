import IwaniecActualAnnularPoisson
import Mathlib.Analysis.InnerProductSpace.PiL2
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Complex Real
open scoped SchwartzMap FourierTransform RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {ι : Type*} [Fintype ι]

def actualSchwartzNegativeLaplacian (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V,E)) : 𝓢(V,E) :=
  -∑ i,SchwartzMap.pderivCLM ℂ (b i) (SchwartzMap.pderivCLM ℂ (b i) f)

theorem actual_schwartz_negative_laplacian_fourier (b : OrthonormalBasis ι ℝ V) (f : 𝓢(V,E)) (ξ : V) :
    𝓕 (actualSchwartzNegativeLaplacian b f) ξ=actualPoissonFrequencyWeight ξ • 𝓕 f ξ := by
  change (SchwartzMap.fourierTransformCLM ℂ (actualSchwartzNegativeLaplacian b f)) ξ= _
  rw [actualSchwartzNegativeLaplacian,map_neg,map_sum]
  change SchwartzMap.delta ℂ E ξ (-∑ i,SchwartzMap.fourierTransformCLM ℂ (SchwartzMap.pderivCLM ℂ (b i) (SchwartzMap.pderivCLM ℂ (b i) f))) = _
  rw [map_neg,map_sum]
  simp_rw [SchwartzMap.delta_apply,SchwartzMap.fourierTransformCLM_apply,actual_fourier_schwartz_second_partial]
  rw [← Finset.sum_smul,← neg_smul]
  have hb : (∑ i, (inner ℝ ξ (b i))^2)=‖ξ‖^2 := by
    simpa [real_inner_comm] using b.sum_sq_inner_right ξ
  have hbc : (∑ i, (↑(inner ℝ ξ (b i)):ℂ)^2) = (↑‖ξ‖:ℂ)^2 := by exact_mod_cast hb
  rw [actualPoissonFrequencyWeight,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  congr 1
  push_cast
  simp_rw [neg_mul, Finset.sum_neg_distrib,neg_neg]
  calc
    _=(4*↑π^2:ℂ)*(∑ i, (↑(inner ℝ ξ (b i)):ℂ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hbc]; rfl

theorem actual_annular_poisson_laplacian (b : OrthonormalBasis ι ℝ V) (g : 𝓢(V,E))
    (r : ℝ) (hr : 0<r) (hK : HasCompactSupport g) (hg : ∀ ξ,‖ξ‖≤r→g ξ=0) :
    actualSchwartzNegativeLaplacian b (actualAnnularPoissonPotential g r hr hK hg)=
      (SchwartzMap.fourierTransformCLE ℂ).symm g := by
  apply (SchwartzMap.fourierTransformCLE ℂ).injective
  rw [(SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply]
  ext ξ
  change 𝓕 (actualSchwartzNegativeLaplacian b (actualAnnularPoissonPotential g r hr hK hg)) ξ=g ξ
  rw [actual_schwartz_negative_laplacian_fourier,actual_annular_poisson_frequency_equation]

#print axioms IwaniecMartin.actualSchwartzNegativeLaplacian
#print axioms IwaniecMartin.actual_schwartz_negative_laplacian_fourier
#print axioms IwaniecMartin.actual_annular_poisson_laplacian
end IwaniecMartin
