import SimplexRadius
import Mathlib.Analysis.Normed.Module.Convex
namespace TruncatedCircumradius
open Set
open scoped BigOperators
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_regular_points (D : ℝ) (hD : 0 < D) :
    ∃ p : Fin (Module.finrank ℝ V + 1) → V, ∀ i j, i ≠ j → dist (p i) (p j)=D := by
  let n := Module.finrank ℝ V
  let W := EuclideanSpace ℝ (Fin (n+1))
  let e := EuclideanSpace.basisFun (ι := Fin (n+1)) (𝕜 := ℝ)
  let ones : W := ∑ i, e i
  have hon : Orthonormal ℝ e := e.orthonormal
  have hone (i : Fin (n+1)) : @inner ℝ W _ (e i) ones = 1 := by
    dsimp [ones]
    rw [inner_sum]
    simp [orthonormal_iff_ite.mp hon]
  have hone2 : @inner ℝ W _ ones ones = n+1 := by
    conv_lhs => arg 2; unfold ones
    rw [sum_inner]
    simp_rw [hone]
    simp
  have hno : (n:ℝ)+1 ≠ 0 := by positivity
  have h1 : ones ≠ 0 := by
    intro h
    have H := hone2
    rw [h,inner_zero_left] at H
    exact hno H.symm
  let H : Submodule ℝ W := (ℝ ∙ ones)ᗮ
  let q : Fin (n+1) → H := fun i => ⟨e i-((n:ℝ)+1)⁻¹ • ones, by
    apply (Submodule.mem_orthogonal_singleton_iff_inner_left).2
    rw [inner_sub_left,real_inner_smul_left,
      hone,hone2,inv_mul_cancel₀ hno,sub_self]⟩
  haveI : Fact (Module.finrank ℝ W = n+1) := ⟨finrank_euclideanSpace_fin⟩
  let T := (OrthonormalBasis.fromOrthogonalSpanSingleton n h1).repr.trans
    (stdOrthonormalBasis ℝ V).repr.symm
  let p : Fin (n+1) → V := fun i => (D/Real.sqrt 2) • T (q i)
  refine ⟨p,?_⟩
  intro i j hij
  have hin : @inner ℝ W _ (e i) (e j) = 0 := (orthonormal_iff_ite.mp hon i j).trans (if_neg hij)
  have hSq : ‖e i-e j‖^2 = 2 := by
    rw [norm_sub_sq_real,hon.norm_eq_one i,hon.norm_eq_one j,hin]
    norm_num
  have hQ : ‖q i-q j‖ = Real.sqrt 2 := by
    change ‖(e i - ((n:ℝ)+1)⁻¹ • ones) - (e j - ((n:ℝ)+1)⁻¹ • ones)‖ = _
    rw [show (e i - ((n:ℝ)+1)⁻¹ • ones) - (e j - ((n:ℝ)+1)⁻¹ • ones) = e i-e j by abel,
      ← hSq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change dist ((D/Real.sqrt 2) • T (q i)) ((D/Real.sqrt 2) • T (q j)) = D
  rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,T.norm_map,hQ,Real.norm_eq_abs,
    abs_of_pos (div_pos hD (by positivity)),div_mul_cancel₀ _ (by positivity)]
end
end TruncatedCircumradius
