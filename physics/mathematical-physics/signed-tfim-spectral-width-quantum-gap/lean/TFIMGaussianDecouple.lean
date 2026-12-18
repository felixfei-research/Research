import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Matrix.Order

namespace SignedTFIM
open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

noncomputable def standardGaussianVector (N : Type*) [Fintype N] : Measure (N → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

theorem standardGaussianVector_mgf {N : Type*} [Fintype N] (c : N → ℝ) :
    (∫ z, Real.exp (c ⬝ᵥ z) ∂(standardGaussianVector N)) = Real.exp ((c ⬝ᵥ c)/2) := by
  unfold standardGaussianVector dotProduct
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : N => gaussianReal 0 1) (fun i (z : ℝ) => Real.exp (c i*z))]
  have h (i : N) : (∫ z, Real.exp (c i*z) ∂(gaussianReal 0 1)) = Real.exp ((c i*c i)/2) := by
    change mgf id (gaussianReal 0 1) (c i) = _
    rw [mgf_id_gaussianReal]
    simp [sq]
  simp_rw [h,← Real.exp_sum]
  congr 1
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem gaussianDecoupling_factor {N : Type*} [Fintype N]
    (L : Matrix N N ℝ) (x : N → ℝ) :
    (∫ z, Real.exp (x ⬝ᵥ (L *ᵥ z)) ∂(standardGaussianVector N)) =
      Real.exp ((x ⬝ᵥ ((L*Lᵀ) *ᵥ x))/2) := by
  have E (z : N → ℝ) : x ⬝ᵥ (L *ᵥ z)=(Lᵀ *ᵥ x) ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
  simp_rw [E,standardGaussianVector_mgf,← Matrix.mulVec_mulVec]
  rw [E]

noncomputable def gaussianFactorMeasure {N : Type*} [Fintype N] (L : Matrix N N ℝ) :
    Measure (N → ℝ) :=
  (standardGaussianVector N).map (fun z => L*ᵥ z)

theorem gaussianDecoupling_covariance {N : Type*} [Fintype N] [DecidableEq N]
    (Q : Matrix N N ℝ) (hQ : Q.PosSemidef) :
    ∃ L : Matrix N N ℝ, Q = L*Lᵀ ∧ ∀ x : N → ℝ,
      (∫ z, Real.exp (x ⬝ᵥ z) ∂(gaussianFactorMeasure L)) = Real.exp ((x ⬝ᵥ (Q*ᵥ x))/2) := by
  let hA := hQ.isHermitian
  let U : Matrix N N ℝ := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => Real.sqrt (hA.eigenvalues i))
  let L := U*D
  have hspec : Q = U*Matrix.diagonal hA.eigenvalues*Uᵀ := by
    simpa [U, Matrix.star_eq_conjTranspose,Matrix.conjTranspose,star_trivial,Matrix.transpose] using hA.spectral_theorem
  have hD : D*Dᵀ=Matrix.diagonal hA.eigenvalues := by
    rw [show Dᵀ=D from Matrix.diagonal_transpose _]
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)
  have hL : Q=L*Lᵀ := by
    rw [hspec,show Lᵀ=Dᵀ*Uᵀ from Matrix.transpose_mul _ _]
    dsimp [L]
    rw [Matrix.mul_assoc U D _, ← Matrix.mul_assoc D Dᵀ Uᵀ, hD, Matrix.mul_assoc]
  refine ⟨L,hL,?_⟩
  intro x
  have hm : Measurable (fun z => L*ᵥ z) := by
    apply measurable_pi_lambda
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))
  have hf : Measurable (fun z => Real.exp (x ⬝ᵥ z)) := by
    apply Real.measurable_exp.comp
    unfold dotProduct
    exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))
  rw [gaussianFactorMeasure,integral_map hm.aemeasurable hf.aestronglyMeasurable,hL]
  exact gaussianDecoupling_factor L x

#print axioms gaussianDecoupling_covariance
end SignedTFIM
