import Mathlib.Analysis.CStarAlgebra.Matrix
import TFIMDipolePhysicalWidth
import TFIMFullGap
import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

namespace SignedTFIM
set_option maxHeartbeats 1000000
open MeasureTheory Metric Matrix
open scoped Matrix.Norms.L2Operator

noncomputable def effectiveDipoleConstant : ℝ :=
  432*gaussNormalization /
    (gaussHalfMoment 1 0 * volume.real (closedBall (0:GaussianE) 1))

theorem effectiveDipole_operator_norm_R_cubed {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (c v : ι → GaussianE) (R d : ℝ) (hR : 0 < R) (hv : ∀ i, ‖v i‖ ≤ d)
    (hsep : ∀ i j, i ≠ j → R ≤ ‖c i-c j‖) :
    ‖physicalDipoleMatrix c v‖ ≤ effectiveDipoleConstant * (d^2/R^3) / 2 := by
  let J := physicalDipoleMatrix c v
  let hJ := physicalDipoleMatrix_hermitian c v
  let C := effectiveDipoleConstant * (d^2/R^3) / 2
  have hb : ∀ i, |hJ.eigenvalues i| ≤ C := (physicalDipole_bounds_R_cubed c v R d hR hv hsep).2
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb (Classical.choice inferInstance))
  let U := hJ.eigenvectorUnitary
  let D : Matrix ι ι ℝ := Matrix.diagonal (RCLike.ofReal ∘ hJ.eigenvalues)
  have hD : ‖D‖ ≤ C := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro x
    change ‖Matrix.toEuclideanLin D x‖ ≤ C*‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hsq : hJ.eigenvalues i ^ 2 ≤ C^2 := (sq_le_sq).mpr (by simpa [abs_of_nonneg hC] using hb i)
    have hcoord : (Matrix.toEuclideanLin D x) i = hJ.eigenvalues i * x i := by
      change WithLp.ofLp (Matrix.toEuclideanLin D x) i = hJ.eigenvalues i * WithLp.ofLp x i
      rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_diagonal]
      rfl
    rw [hcoord]
    simp only [Real.norm_eq_abs,sq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hU : ‖(U : Matrix ι ι ℝ)‖ = 1 := CStarRing.norm_coe_unitary U
  change ‖J‖ ≤ C
  calc
    ‖J‖ = ‖(U : Matrix ι ι ℝ)*D*star (U : Matrix ι ι ℝ)‖ := congrArg norm hJ.spectral_theorem
    _ ≤ ‖(U : Matrix ι ι ℝ)*D‖*‖star (U : Matrix ι ι ℝ)‖ := norm_mul_le _ _
    _ ≤ (‖(U : Matrix ι ι ℝ)‖*‖D‖)*‖star (U : Matrix ι ι ℝ)‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ C := by simpa only [norm_star,hU,one_mul,mul_one] using hD

/-- The finite effective dipole-doublet high-field corollary, with a sufficient
field threshold independent of the number and geometry of the sites. -/
theorem effectiveDipole_highField_gap {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (c v : ι → GaussianE) (R d : ℝ) (B h : ι → ℝ)
    (hR : 0 < R) (hv : ∀ i, ‖v i‖ ≤ d)
    (hsep : ∀ i j, i ≠ j → R ≤ ‖c i-c j‖)
    (hf : effectiveDipoleConstant * (d^2/R^3) < leastField B) :
    let J := physicalDipoleMatrix c v
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, ∀ j ≠ i₀,
      2*Real.sqrt (leastField B * (leastField B-effectiveDipoleConstant*(d^2/R^3))) ≤
        ha.eigenvalues j-ha.eigenvalues i₀ := by
  let J := physicalDipoleMatrix c v
  let hJ := physicalDipoleMatrix_hermitian c v
  have hw : interactionWidth J hJ ≤ effectiveDipoleConstant * (d^2/R^3) :=
    (physicalDipole_bounds_R_cubed c v R d hR hv hsep).1
  have hη : 0 ≤ leastField B := (interactionWidth_nonneg J hJ).trans (hw.trans hf.le)
  obtain ⟨i₀,hi⟩ := signedTFIM_sharp_quantum_lower_gap J hJ B h (hw.trans_lt hf)
  refine ⟨i₀,fun j hji => ?_⟩
  refine le_trans ?_ (hi j hji)
  unfold sharpRate
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hw _) hη)) (by norm_num)

theorem interactionWidth_le_two_l2_norm {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (J : Matrix ι ι ℝ) (hJ : J.IsHermitian) : interactionWidth J hJ ≤ 2*‖J‖ := by
  let s := Finset.univ.image hJ.eigenvalues
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
  have hb (i : ι) : |hJ.eigenvalues i| ≤ ‖J‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem (hJ.eigenvalues_mem_spectrum_real i)
  change s.max' hs-s.min' hs ≤ _
  rw [←hi, ←hj]
  linarith [(abs_le.mp (hb i)).1,(abs_le.mp (hb j)).2]

/-- The same uniform gap is valid for either common sign convention. -/
theorem effectiveDipole_signed_highField_gap {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    (c v : ι → GaussianE) (R d : ℝ) (B h : ι → ℝ) (negative : Bool)
    (hR : 0 < R) (hv : ∀ i, ‖v i‖ ≤ d)
    (hsep : ∀ i j, i ≠ j → R ≤ ‖c i-c j‖)
    (hf : effectiveDipoleConstant * (d^2/R^3) < leastField B) :
    let J := if negative then -physicalDipoleMatrix c v else physicalDipoleMatrix c v
    let ha := tfimMatrix_hermitian J h B
    ∃ i₀, ∀ j ≠ i₀,
      2*Real.sqrt (leastField B * (leastField B-effectiveDipoleConstant*(d^2/R^3))) ≤
        ha.eigenvalues j-ha.eigenvalues i₀ := by
  let J := if negative then -physicalDipoleMatrix c v else physicalDipoleMatrix c v
  have hJ : J.IsHermitian := by
    unfold J
    split
    · exact (physicalDipoleMatrix_hermitian c v).neg
    · exact physicalDipoleMatrix_hermitian c v
  have hn : ‖J‖ ≤ effectiveDipoleConstant*(d^2/R^3)/2 := by
    unfold J
    split <;> simpa using effectiveDipole_operator_norm_R_cubed c v R d hR hv hsep
  have hw : interactionWidth J hJ ≤ effectiveDipoleConstant*(d^2/R^3) := by
    linarith [interactionWidth_le_two_l2_norm J hJ]
  have hη : 0 ≤ leastField B := (interactionWidth_nonneg J hJ).trans (hw.trans hf.le)
  obtain ⟨i₀,hi⟩ := signedTFIM_sharp_quantum_lower_gap J hJ B h (hw.trans_lt hf)
  refine ⟨i₀,fun j hji => le_trans ?_ (hi j hji)⟩
  unfold sharpRate
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hw _) hη)) (by norm_num)

#print axioms effectiveDipole_signed_highField_gap
#print axioms effectiveDipole_operator_norm_R_cubed
#print axioms effectiveDipole_highField_gap
end SignedTFIM
