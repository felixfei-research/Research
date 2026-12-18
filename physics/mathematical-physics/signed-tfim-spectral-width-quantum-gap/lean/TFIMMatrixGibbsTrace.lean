import TFIMGibbsSpectralLimit
import TFIMGroundSupport
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

namespace SignedTFIM
open scoped Matrix BigOperators

theorem matrixHeatKernel_spectral {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (hA : A.IsHermitian) (t : ℝ) :
    NormedSpace.exp ℝ ((-t) • A) =
      let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
      U * Matrix.diagonal (fun i => Real.exp (-(hA.eigenvalues i)*t)) * Uᴴ := by
  let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hun : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_of_mul_eq_one U.det Uᴴ.det (by simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det hU))
  have hInv : U⁻¹=Uᴴ := Matrix.inv_eq_right_inv hU
  have hspec : A = U*Matrix.diagonal hA.eigenvalues*Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hscaled : (-t) • A = U*Matrix.diagonal (fun i => -t*hA.eigenvalues i)*Uᴴ := by
    calc
      _ = (-t) • (U*Matrix.diagonal hA.eigenvalues*Uᴴ) := congrArg (fun Y : Matrix σ σ ℝ => (-t) • Y) hspec
      _ = U * Matrix.diagonal ((-t) • hA.eigenvalues) * Uᴴ := by
        rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := rfl
  rw [hscaled, ← hInv,Matrix.exp_conj _ _ _ hun,Matrix.exp_diagonal]
  change U * Matrix.diagonal (NormedSpace.exp ℝ (fun i => -t*hA.eigenvalues i)) * U⁻¹ = _
  rw [hInv]
  have hex : NormedSpace.exp ℝ (fun i : σ => -t*hA.eigenvalues i) =
      (fun i => Real.exp (-(hA.eigenvalues i)*t)) := by
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    congr 1
    ring
  rw [hex]


noncomputable def diagonalObservableEntries {σ ι : Type*} [Fintype σ]
    (e : ι → EuclideanSpace ℝ σ) (f : σ → ℝ) : Matrix ι ι ℝ :=
  fun i j => inner ℝ (e i) (diagonalAct f (e j))

theorem diagonalObservableEntries_symm {σ ι : Type*} [Fintype σ]
    (e : ι → EuclideanSpace ℝ σ) (f : σ → ℝ) (i j : ι) :
    diagonalObservableEntries e f i j=diagonalObservableEntries e f j i := by
  simp only [diagonalObservableEntries,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  change f k*e j k*e i k=f k*e i k*e j k
  ring

noncomputable def shiftedSpectralHeat {ι : Type*} [DecidableEq ι]
    (E : ι → ℝ) (i₀ : ι) (β : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => shiftedGibbsWeight (E i₀) (E i) β

theorem spectralHeat_insertions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (i₀ : ι) (O : Matrix ι ι ℝ) (hO : ∀ i j, O i j = O j i) (t β : ℝ) :
    Matrix.trace (shiftedSpectralHeat E i₀ (β-t) * O * shiftedSpectralHeat E i₀ t * O) =
      ∑ i, shiftedGibbsWeight (E i₀) (E i) β *
        ∑ j, Real.exp (-(E j-E i)*t)*(O j i)^2 := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [shiftedSpectralHeat,Matrix.mul_diagonal,Matrix.diagonal_mul,hO i j]
  unfold shiftedGibbsWeight
  have h : Real.exp (-(E i - E i₀) * (β-t)) * Real.exp (-(E j-E i₀)*t) =
      Real.exp (-(E i-E i₀)*β) * Real.exp (-(E j-E i)*t) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-(E i - E i₀) * (β-t)) * Real.exp (-(E j-E i₀)*t))*(O j i)^2 := by ring
    _ = _ := by rw [h]; ring

theorem gibbsSpectralDiagonalCov_eq_shifted_trace {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ σ)) (i₀ : ι)
    (E : ι → ℝ) (f : σ → ℝ) (t β : ℝ) :
      let O := diagonalObservableEntries e f
      let Z := (shiftedSpectralHeat E i₀ β).trace
      gibbsSpectralDiagonalCov e i₀ E f t β =
        (shiftedSpectralHeat E i₀ (β-t) * O * shiftedSpectralHeat E i₀ t * O).trace/Z -
        ((shiftedSpectralHeat E i₀ β * O).trace/Z)^2 := by
  dsimp only
  rw [spectralHeat_insertions E i₀ _ (diagonalObservableEntries_symm e f)]
  unfold gibbsSpectralDiagonalCov spectralGibbsMean
  simp [shiftedSpectralHeat, Matrix.trace, Matrix.diagonal_mul, diagonalObservableEntries]


def orthogonalConj {σ : Type*} [Fintype σ]
    (U D : Matrix σ σ ℝ) := U*D*Uᴴ

theorem orthogonalConj_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U D F : Matrix σ σ ℝ) (hU : Uᴴ*U=1) :
    orthogonalConj U D * orthogonalConj U F = orthogonalConj U (D*F) := by
  unfold orthogonalConj
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

theorem orthogonalConj_trace {σ : Type*} [Fintype σ] [DecidableEq σ]
    (U D : Matrix σ σ ℝ) (hU : Uᴴ*U=1) :
    (orthogonalConj U D).trace = D.trace := by
  unfold orthogonalConj
  rw [Matrix.trace_mul_cycle, hU,Matrix.one_mul]

theorem diagonalObservable_basis_change {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (hA : A.IsHermitian) (f : σ → ℝ) :
    let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
    diagonalObservableEntries hA.eigenvectorBasis f = Uᴴ*Matrix.diagonal f*U := by
  dsimp only
  ext i j
  conv_rhs => rw [Matrix.mul_apply]; enter [2,x]; rw [Matrix.mul_diagonal]
  simp only [diagonalObservableEntries, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  change f k*hA.eigenvectorBasis j k*hA.eigenvectorBasis i k =
     (hA.eigenvectorBasis i k*f k)*hA.eigenvectorBasis j k
  ring

theorem matrixHeatKernel_shifted_spectral {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (hA : A.IsHermitian) (E₀ t : ℝ) :
    NormedSpace.exp ℝ ((-t) • (A-E₀ • (1 : Matrix σ σ ℝ))) =
      let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
      orthogonalConj U (Matrix.diagonal (fun i => shiftedGibbsWeight E₀ (hA.eigenvalues i) t)) := by
  let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hun : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (isUnit_of_mul_eq_one U.det Uᴴ.det (by simpa only [Matrix.det_mul,Matrix.det_one] using congrArg Matrix.det hU))
  have hInv : U⁻¹=Uᴴ := Matrix.inv_eq_right_inv hU
  have hspec : A = U*Matrix.diagonal hA.eigenvalues*Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have he : E₀ • (1 : Matrix σ σ ℝ)=U*Matrix.diagonal (fun _ => E₀)*Uᴴ := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  have hshift : A-E₀ • (1 : Matrix σ σ ℝ) = U*Matrix.diagonal (fun i => hA.eigenvalues i-E₀)*Uᴴ := by
    calc
      _ = U*Matrix.diagonal hA.eigenvalues*Uᴴ-U*Matrix.diagonal (fun _ => E₀)*Uᴴ := congrArg₂ (·-·) hspec he
      _ = _ := by rw [← sub_mul,← mul_sub,Matrix.diagonal_sub]
  have hscaled : (-t) • (A-E₀ • (1 : Matrix σ σ ℝ)) =
      U*Matrix.diagonal ((-t) • (fun i => hA.eigenvalues i-E₀))*Uᴴ := by
    calc
      _ = (-t) • (U*Matrix.diagonal (fun i => hA.eigenvalues i-E₀)*Uᴴ) :=
        congrArg (fun Y : Matrix σ σ ℝ => (-t) • Y) hshift
      _ = _ := by rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hscaled, ← hInv,Matrix.exp_conj _ _ _ hun,Matrix.exp_diagonal,hInv]
  have hex : NormedSpace.exp ℝ ((-t) • (fun i : σ => hA.eigenvalues i-E₀)) =
      (fun i => shiftedGibbsWeight E₀ (hA.eigenvalues i) t) := by
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    dsimp [shiftedGibbsWeight]
    congr 1
    change -t*(hA.eigenvalues i-E₀) = -(hA.eigenvalues i-E₀)*t
    ring
  rw [hex]
  rfl


noncomputable def matrixConnectedGibbs {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (E₀ : ℝ) (f : σ → ℝ) (t β : ℝ) : ℝ :=
  let K := fun v : ℝ => NormedSpace.exp ℝ ((-v) • (A-E₀ • (1 : Matrix σ σ ℝ)))
  let F := Matrix.diagonal f
  (K (β-t) * F * K t * F).trace/(K β).trace - ((K β*F).trace/(K β).trace)^2

theorem matrixConnectedGibbs_eq_spectral {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (hA : A.IsHermitian) (i₀ : σ) (f : σ → ℝ) (t β : ℝ) :
    matrixConnectedGibbs A (hA.eigenvalues i₀) f t β =
      gibbsSpectralDiagonalCov hA.eigenvectorBasis i₀ hA.eigenvalues f t β := by
  let U : Matrix σ σ ℝ := hA.eigenvectorUnitary
  let O := diagonalObservableEntries hA.eigenvectorBasis f
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hO : Matrix.diagonal f = orthogonalConj U O := by
    dsimp [O]
    rw [diagonalObservable_basis_change]
    change Matrix.diagonal f = U*(Uᴴ*Matrix.diagonal f*U)*Uᴴ
    rw [← Matrix.mul_assoc U (Uᴴ*Matrix.diagonal f) U,
      ← Matrix.mul_assoc U Uᴴ (Matrix.diagonal f), hU',Matrix.one_mul,
      Matrix.mul_assoc,hU',Matrix.mul_one]
  have hK (v : ℝ) : NormedSpace.exp ℝ ((-v) • (A-hA.eigenvalues i₀ • (1 : Matrix σ σ ℝ))) =
      orthogonalConj U (shiftedSpectralHeat hA.eigenvalues i₀ v) :=
    matrixHeatKernel_shifted_spectral A hA (hA.eigenvalues i₀) v
  unfold matrixConnectedGibbs
  dsimp only
  simp only [hK,hO,orthogonalConj_mul _ _ _ hU,orthogonalConj_trace _ _ hU]
  exact (gibbsSpectralDiagonalCov_eq_shifted_trace hA.eigenvectorBasis i₀ hA.eigenvalues f t β).symm

#print axioms matrixConnectedGibbs_eq_spectral
#print axioms matrixHeatKernel_shifted_spectral
#print axioms diagonalObservable_basis_change
#print axioms gibbsSpectralDiagonalCov_eq_shifted_trace
#print axioms matrixHeatKernel_spectral
end SignedTFIM
