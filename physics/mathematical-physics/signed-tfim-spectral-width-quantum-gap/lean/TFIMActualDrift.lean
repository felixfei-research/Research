import TFIMGibbsConjugation
import TFIMActualObservableGradient
namespace SignedTFIM
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
noncomputable def actualQuadraticPart (P : Matrix N N ℝ) (x : EuclideanSpace ℝ (N × ZMod M)) :=
  quadratic (sameTimeOperator P) (fun j => x j)/2

theorem actualPotential_globalPartition (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ) :
    finiteTFIMGaussianPotential (M := M) P B h δ =
      fun x => actualQuadraticPart P x -
        Real.log (affineSpinZ (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) x) := by
  funext x
  unfold finiteTFIMGaussianPotential actualQuadraticPart affineSpinZ affineSpinWeight gaussianGlobalOffset
    gaussianGlobalFeature gaussianSiteOffset
  congr 3
  funext σ
  rw [Fintype.sum_prod_type]

/-- In each actual space-time coordinate the interacting Gibbs drift differs
from its quadratic precision drift by a bounded spin mean, uniformly in the field. -/
theorem actualTFIM_driftDifference_bounded (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ)
    (a : N × ZMod M) (x : EuclideanSpace ℝ (N × ZMod M)) :
    |dirD (EuclideanSpace.single a (1:ℝ)) (finiteTFIMGaussianPotential P B h δ) x -
      dirD (EuclideanSpace.single a (1:ℝ)) (actualQuadraticPart P) x| ≤ Real.sqrt δ := by
  let L : EuclideanSpace ℝ (N × ZMod M) → ℝ := fun y =>
    Real.log (affineSpinZ (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) y)
  have hq : ContDiff ℝ 1 (actualQuadraticPart (M := M) P) := by
    unfold actualQuadraticPart quadratic
    fun_prop
  have hL : ContDiff ℝ 1 L := (affineSpinZ_smooth _ _ |>.of_le (by norm_num)).log
    (fun y => (affineSpinZ_pos _ _ y).ne')
  rw [actualPotential_globalPartition, dirD_sub_of_diff _ _ _ L
       (hq.differentiable le_rfl x) (hL.differentiable le_rfl x), sub_sub_cancel_left, abs_neg]
  change |dirD (EuclideanSpace.single a 1)
    (fun y => Real.log (affineSpinZ (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) y)) x| ≤ _
  rw [logAffineSpinZ_dirD]
  simp_rw [gaussianGlobalFeature_single]
  exact gaussianObservableMean_abs_le B h δ _ _
    (fun σ => by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      show |spinValue (σ a)| = 1 by cases σ a <;> simp [spinValue], mul_one]) x

#print axioms actualTFIM_driftDifference_bounded
end SignedTFIM
