import CriticalRange.ActualGaussianRegression
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.LinearMapPiProd

/-! Actual finite covariance normal equations and their innovation
law. The matrix is computed from the given Gaussian block, not from a
separately supplied variance. Invertibility from the named SLND input
is kept in the anchored application. -/

open Set Function MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ProbabilityTheory

namespace CriticalRange
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]

def finiteGaussianPredictor (a : J → ℝ) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • (ContinuousLinearMap.proj i)

@[simp] theorem finiteGaussianPredictor_apply (a : J → ℝ) (x : J → ℝ) :
    finiteGaussianPredictor a x = ∑ i, a i*x i := by
  simp [finiteGaussianPredictor,ContinuousLinearMap.sum_apply,smul_eq_mul]

def gaussianPredecessorCoordinate (i : J) : ((J → ℝ) × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (J → ℝ) ℝ)

def gaussianResponseCoordinate : ((J → ℝ) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (J → ℝ) ℝ

def finiteGaussianGram (ξ : Measure ((J → ℝ) × ℝ)) : Matrix J J ℝ :=
  fun i j => cov[gaussianPredecessorCoordinate i,gaussianPredecessorCoordinate j; ξ]

def finiteGaussianCross (ξ : Measure ((J → ℝ) × ℝ)) : J → ℝ :=
  fun i => cov[gaussianPredecessorCoordinate i,gaussianResponseCoordinate; ξ]

def actualGaussianNormalCoefficients (ξ : Measure ((J → ℝ) × ℝ)) : J → ℝ :=
  (finiteGaussianGram ξ)⁻¹ *ᵥ finiteGaussianCross ξ

theorem actual_gaussian_normal_coefficients_equation
    (ξ : Measure ((J → ℝ) × ℝ)) (hdet : IsUnit (finiteGaussianGram ξ).det) :
    finiteGaussianGram ξ *ᵥ actualGaussianNormalCoefficients ξ = finiteGaussianCross ξ := by
  unfold actualGaussianNormalCoefficients
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hdet,Matrix.one_mulVec]

private theorem pred_memLp (ξ : Measure ((J → ℝ) × ℝ)) [IsGaussian ξ] (i : J) :
    MemLp (gaussianPredecessorCoordinate i) 2 ξ :=
  IsGaussian.memLp_dual ξ (gaussianPredecessorCoordinate i) 2 (by norm_num)

private theorem scalar_finite_dual (r : ℝ →L[ℝ] ℝ) (x : ℝ) : r x = r 1*x := by
  calc
    r x = r (x • (1:ℝ)) := by simp [smul_eq_mul]
    _ = r 1*x := by rw [map_smul,smul_eq_mul,mul_comm]

/-- The matrix normal equations imply vanishing covariance against
every linear continuous observation on the actual predecessor block. -/
theorem actual_gaussian_finite_normal_equations
    (ξ : Measure ((J → ℝ) × ℝ)) [IsGaussian ξ]
    (a : J → ℝ) (h : finiteGaussianGram ξ *ᵥ a = finiteGaussianCross ξ) :
    ∀ l : StrongDual ℝ (J → ℝ),
      cov[l ∘ Prod.fst,(fun x : (J → ℝ) × ℝ => x.2-finiteGaussianPredictor a x.1); ξ] = 0 := by
  let R : ((J → ℝ) × ℝ) →L[ℝ] ℝ := gaussianResponseCoordinate -
    (finiteGaussianPredictor a).comp (ContinuousLinearMap.fst ℝ (J → ℝ) ℝ)
  have hr : MemLp R 2 ξ := IsGaussian.memLp_dual ξ R 2 (by norm_num)
  have hresponse : MemLp (gaussianResponseCoordinate : ((J → ℝ) × ℝ) →L[ℝ] ℝ) 2 ξ :=
    IsGaussian.memLp_dual ξ gaussianResponseCoordinate 2 (by norm_num)
  have hpred : MemLp (fun x : (J → ℝ) × ℝ => finiteGaussianPredictor a x.1) 2 ξ :=
    IsGaussian.memLp_dual ξ ((finiteGaussianPredictor a).comp
      (ContinuousLinearMap.fst ℝ (J → ℝ) ℝ)) 2 (by norm_num)
  have hrow (i : J) : cov[gaussianPredecessorCoordinate i,R; ξ] = 0 := by
    change cov[gaussianPredecessorCoordinate i,
      (gaussianResponseCoordinate : (J → ℝ) × ℝ → ℝ) - (fun x => finiteGaussianPredictor a x.1); ξ] = 0
    rw [covariance_sub_right (pred_memLp ξ i) hresponse hpred]
    have heq : (fun x : (J → ℝ) × ℝ => finiteGaussianPredictor a x.1) =
        (fun x => ∑ j, a j * gaussianPredecessorCoordinate j x) := by
      funext x
      exact finiteGaussianPredictor_apply a x.1
    have hweighted (j : J) : MemLp (fun x => a j*gaussianPredecessorCoordinate j x) 2 ξ :=
      (pred_memLp ξ j).const_mul _
    rw [heq,covariance_fun_sum_right hweighted (pred_memLp ξ i)]
    simp_rw [covariance_mul_right]
    have hrow' := congrFun h i
    change (∑ j, finiteGaussianGram ξ i j*a j) = finiteGaussianCross ξ i at hrow'
    have hs : (∑ j, a j*cov[gaussianPredecessorCoordinate i,gaussianPredecessorCoordinate j; ξ])
        = finiteGaussianCross ξ i := by
      calc
        _ = ∑ j, finiteGaussianGram ξ i j*a j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          exact mul_comm _ _
        _ = _ := hrow'
    change finiteGaussianCross ξ i -
      (∑ j, a j*cov[gaussianPredecessorCoordinate i,gaussianPredecessorCoordinate j; ξ]) = 0
    rw [hs,sub_self]
  intro l
  let c (i : J) : ℝ := l (ContinuousLinearMap.single ℝ (fun _ : J => ℝ) i 1)
  have hl : l ∘ Prod.fst = fun x : (J → ℝ) × ℝ =>
      ∑ i, c i * gaussianPredecessorCoordinate i x := by
    funext x
    change l x.1 = ∑ i, c i*x.1 i
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : J => ℝ) l x.1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact scalar_finite_dual (l.comp (ContinuousLinearMap.single ℝ (fun _ : J => ℝ) i)) (x.1 i)
  have hterm (i : J) : MemLp (fun x => c i*gaussianPredecessorCoordinate i x) 2 ξ :=
    (pred_memLp ξ i).const_mul _
  change cov[l ∘ Prod.fst,R; ξ] = 0
  rw [hl,covariance_fun_sum_left hterm hr]
  simp_rw [covariance_mul_left,hrow,mul_zero,Finset.sum_const_zero]

/-- Positive actual covariance quadratic forms supply invertibility, not
an abstract determinant oracle. -/
theorem actual_gaussian_gram_unit_of_quadratic_positive
    (ξ : Measure ((J → ℝ) × ℝ))
    (hq : ∀ a : J → ℝ, a ≠ 0 → 0 < a ⬝ᵥ (finiteGaussianGram ξ *ᵥ a)) :
    IsUnit (finiteGaussianGram ξ).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b h
  by_contra hab
  have hz : finiteGaussianGram ξ *ᵥ (a-b) = 0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  have hpos := hq (a-b) (sub_ne_zero.mpr hab)
  rw [hz,dotProduct_zero] at hpos
  exact (lt_irrefl 0) hpos

/-- True product innovation law for the exactly solved finite system. -/
theorem actual_gaussian_solved_innovation_joint_law
    (ξ : Measure ((J → ℝ) × ℝ)) [IsGaussian ξ] (hdet : IsUnit (finiteGaussianGram ξ).det) :
    let a := finiteGaussianPredictor (actualGaussianNormalCoefficients ξ)
    ξ.map (gaussianInnovationShear a) =
      (ξ.map Prod.fst).prod (gaussianReal
        (∫ x, x.2-a x.1 ∂ξ) (Var[(fun x : (J → ℝ) × ℝ => x.2-a x.1); ξ]).toNNReal) := by
  dsimp only
  exact gaussian_linear_innovation_joint_law ξ _
    (actual_gaussian_finite_normal_equations ξ _
      (actual_gaussian_normal_coefficients_equation ξ hdet))

end
end CriticalRange
