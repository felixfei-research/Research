import CriticalRange.ActualFiniteGaussianPredictor
import CriticalRange.ActualAnchoredGaussian
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The classical Pitt finite scalar strong local nondeterminism
inequality is a named input about the isotropic covariance. Its actual
application is verified: the real anchored predecessor Gram form is
positive by that inequality, its normal system is solved, and the same
actual resulting innovation law has the exact anchor-and-predecessor
variance lower bound. The argument does not assume conditional
independence, an abstract variance, or invertibility of the covariance. -/

open Set Function MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ProbabilityTheory
namespace CriticalRange
noncomputable section

variable {V : Type*} [NormedAddCommGroup V]

def criticalCovarianceQuadratic {J : Type} [Fintype J] (H : ℝ) (u : J → V)
    (a : J → ℝ) : ℝ :=
  ∑ i, ∑ j, a i*a j*isotropicFBMCovariance H (u i) (u j)

/-- Pitt's classical finite residual inequality, in its linear-predictor
formulation: coefficients of predecessors are arbitrary, the target
coefficient is one, and the origin is always included in the nearest
distance. For isotropic fBM this theorem applies for 0 < H < 1. -/
def PittFiniteScalarSLND (V : Type*) [NormedAddCommGroup V] (H c : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (u : J → V) (k : J) (a : J → ℝ) (δ : ℝ),
    a k = 1 → 0 ≤ δ → δ ≤ ‖u k‖ →
    (∀ j, j ≠ k → δ ≤ ‖u k-u j‖) →
    c*δ^(2*H) ≤ criticalCovarianceQuadratic H u a

private theorem critical_covariance_scale_normalized {J : Type} [Fintype J]
    (H : ℝ) (u : J → V) (a : J → ℝ) (k : J) (hk : a k ≠ 0) :
    criticalCovarianceQuadratic H u a =
      (a k)^2*criticalCovarianceQuadratic H u (fun i => a i/a k) := by
  unfold criticalCovarianceQuadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  field_simp [hk] <;> ring

/-- Distinct nonzero actual shifted points give positive definite
predecessor covariance. A nonzero form is divided by one of its
nonzero coefficients and tested using the classical bound there. -/
theorem critical_covariance_quadratic_positive_of_pitt {J : Type}
    [Fintype J] [DecidableEq J] (H c : ℝ) (hc : 0<c)
    (hpitt : PittFiniteScalarSLND V H c) (u : J → V)
    (hu : Injective u) (hu0 : ∀ i, u i ≠ 0) (a : J → ℝ) (ha : a ≠ 0) :
    0 < criticalCovarianceQuadratic H u a := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra hn
    apply ha
    funext i
    exact not_not.mp (fun hi => hn ⟨i,hi⟩)
  let D : Finset ℝ := insert ‖u k‖ ((Finset.univ.erase k).image (fun j => ‖u k-u j‖))
  have hD : D.Nonempty := ⟨‖u k‖,Finset.mem_insert_self _ _⟩
  let δ := D.min' hD
  have hδ : 0<δ := (Finset.lt_min'_iff D hD).mpr (by
    intro d hd
    rcases Finset.mem_insert.mp hd with h|h
    · exact h.symm ▸ norm_pos_iff.mpr (hu0 k)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact norm_pos_iff.mpr (sub_ne_zero.mpr
        (fun hkj => (Finset.mem_erase.mp hj).1 (hu hkj).symm)))
  have hδ0 : δ ≤ ‖u k‖ := Finset.min'_le D _ (Finset.mem_insert_self _ _)
  have hδp (j : J) (hj : j ≠ k) : δ ≤ ‖u k-u j‖ :=
    Finset.min'_le D _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩))
  have hP := hpitt u k (fun i => a i/a k) δ (div_self hk) hδ.le hδ0 hδp
  rw [critical_covariance_scale_normalized H u a k hk]
  exact mul_pos (sq_pos_of_ne_zero hk)
    ((mul_pos hc (Real.rpow_pos_of_pos hδ _)).trans_le hP)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def anchoredGaussianSplit : (Option J → ℝ) →L[ℝ] ((J → ℝ) × ℝ) :=
  (ContinuousLinearMap.pi (fun i : J => ContinuousLinearMap.proj (some i))).prod
    (ContinuousLinearMap.proj none)

def actualAnchoredSplitLaw (ξ : Measure (I → ℝ)) (i₀ : I) (j : Option J → I) :
    Measure ((J → ℝ) × ℝ) :=
  (actualAnchoredSampleLaw ξ i₀ j).map anchoredGaussianSplit

instance actualAnchoredSplitLaw_gaussian (ξ : Measure (I → ℝ)) [IsGaussian ξ]
    (i₀ : I) (j : Option J → I) : IsGaussian (actualAnchoredSplitLaw ξ i₀ j) := by
  let ν : Measure (Option J → ℝ) := actualAnchoredSampleLaw ξ i₀ j
  let L : (Option J → ℝ) →L[ℝ] ((J → ℝ) × ℝ) := anchoredGaussianSplit (J:=J)
  letI : IsGaussian ν := actualAnchoredSampleLaw_gaussian ξ i₀ j
  change IsGaussian (ν.map L)
  exact isGaussian_map (E:=Option J → ℝ) (F:=(J → ℝ) × ℝ) (μ:=ν) L

theorem actual_anchored_predecessor_gram (ξ : Measure (I → ℝ)) [IsGaussian ξ]
    (H : ℝ) (hH : 0<H) (t : I → V) (i₀ : I) (j : Option J → I)
    (hcov : ∀ a b : I, cov[(fun x : I → ℝ => x a),(fun x : I → ℝ => x b); ξ] =
      isotropicFBMCovariance H (t a) (t b)) (i k : J) :
    finiteGaussianGram (actualAnchoredSplitLaw ξ i₀ j) i k =
      isotropicFBMCovariance H (t (j (some i))-t i₀) (t (j (some k))-t i₀) := by
  unfold finiteGaussianGram actualAnchoredSplitLaw
  rw [covariance_map (gaussianPredecessorCoordinate i).continuous.measurable.aestronglyMeasurable
    (gaussianPredecessorCoordinate k).continuous.measurable.aestronglyMeasurable
    (anchoredGaussianSplit (J:=J)).continuous.measurable.aemeasurable]
  exact actual_anchored_gaussian_covariance ξ H hH t i₀ j hcov (some i) (some k)

def criticalInnovationWeights (a : J → ℝ) : Option J → ℝ
  | none => 1
  | some i => -a i

/-- Variance is evaluated on the exact transported anchored law. -/
theorem actual_anchored_split_residual_variance (ξ : Measure (I → ℝ)) [IsGaussian ξ]
    (H : ℝ) (hH : 0<H) (t : I → V) (i₀ : I) (j : Option J → I)
    (hcov : ∀ i l : I, cov[(fun x : I → ℝ => x i),(fun x : I → ℝ => x l); ξ] =
      isotropicFBMCovariance H (t i) (t l)) (a : J → ℝ) :
    Var[(fun z : (J → ℝ) × ℝ => z.2-finiteGaussianPredictor a z.1);
      actualAnchoredSplitLaw ξ i₀ j] =
      criticalCovarianceQuadratic H (fun i => t (j i)-t i₀) (criticalInnovationWeights a) := by
  let R : ((J → ℝ) × ℝ) →L[ℝ] ℝ :=
    gaussianResponseCoordinate - (finiteGaussianPredictor a).comp
      (ContinuousLinearMap.fst ℝ (J → ℝ) ℝ)
  change Var[R;(actualAnchoredSampleLaw ξ i₀ j).map anchoredGaussianSplit] = _
  rw [variance_map R.continuous.measurable.aemeasurable
    (anchoredGaussianSplit (J:=J)).continuous.measurable.aemeasurable]
  have hform : (R : (J → ℝ) × ℝ → ℝ) ∘ anchoredGaussianSplit =
      (fun z : Option J → ℝ => ∑ i, criticalInnovationWeights a i*z i) := by
    funext z
    change z none - finiteGaussianPredictor a (fun i => z (some i)) = _
    rw [finiteGaussianPredictor_apply,Fintype.sum_option]
    simp [criticalInnovationWeights,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [hform]
  exact actual_anchored_linear_residual_variance ξ H hH t i₀ j hcov _

/-- Nearest actual predecessor or anchor, even for an empty
predecessor block. -/
def literalAnchoredNearestPredecessor (u : Option J → V) : ℝ :=
  (insert ‖u none‖ (Finset.univ.image (fun k : J => ‖u none-u (some k)‖))).min'
    ⟨‖u none‖,Finset.mem_insert_self _ _⟩

theorem literal_anchored_nearest_nonneg (u : Option J → V) :
    0 ≤ literalAnchoredNearestPredecessor u := by
  unfold literalAnchoredNearestPredecessor
  apply Finset.le_min' _ _ _
  intro r hr
  rcases Finset.mem_insert.mp hr with h|h
  · exact h.symm ▸ norm_nonneg _
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact norm_nonneg _

theorem literal_anchored_nearest_le_origin (u : Option J → V) :
    literalAnchoredNearestPredecessor u ≤ ‖u none‖ := by
  unfold literalAnchoredNearestPredecessor
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem literal_anchored_nearest_le_predecessor (u : Option J → V) (k : J) :
    literalAnchoredNearestPredecessor u ≤ ‖u none-u (some k)‖ := by
  unfold literalAnchoredNearestPredecessor
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))

/-- The actual anchored split has a solved innovation law with a true
Pitt variance lower bound at the nearest distance. Only distinct nonzero
shifted predecessors are needed to solve the system; the target may
coincide with them, in which case the lower bound is zero. -/
theorem actual_anchored_solved_gaussian_innovation_with_SLND
    (ξ : Measure (I → ℝ)) [IsGaussian ξ] (H c : ℝ) (hH : 0<H) (hc : 0<c)
    (hpitt : PittFiniteScalarSLND V H c) (t : I → V) (i₀ : I) (j : Option J → I)
    (hcov : ∀ i l : I, cov[(fun x : I → ℝ => x i),(fun x : I → ℝ => x l); ξ] =
      isotropicFBMCovariance H (t i) (t l))
    (hp : Injective (fun k : J => t (j (some k))-t i₀))
    (hp0 : ∀ k : J, t (j (some k))-t i₀ ≠ 0) :
    let ν := actualAnchoredSplitLaw ξ i₀ j
    let a := finiteGaussianPredictor (actualGaussianNormalCoefficients ν)
    let R := fun z : (J → ℝ) × ℝ => z.2-a z.1
    let δ := literalAnchoredNearestPredecessor (fun i => t (j i)-t i₀)
    ν.map (gaussianInnovationShear a) =
        (ν.map Prod.fst).prod (gaussianReal (∫ z, R z ∂ν) (Var[R;ν]).toNNReal) ∧
      c*δ^(2*H) ≤ Var[R;ν] := by
  let ν := actualAnchoredSplitLaw ξ i₀ j
  letI : IsGaussian ν := actualAnchoredSplitLaw_gaussian ξ i₀ j
  let u : Option J → V := fun i => t (j i)-t i₀
  let uP : J → V := fun k => u (some k)
  have hdet : IsUnit (finiteGaussianGram ν).det := by
    apply actual_gaussian_gram_unit_of_quadratic_positive
    intro a ha
    have hQ : a ⬝ᵥ (finiteGaussianGram ν *ᵥ a) = criticalCovarianceQuadratic H uP a := by
      simp only [dotProduct,Matrix.mulVec,criticalCovarianceQuadratic]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [actual_anchored_predecessor_gram ξ H hH t i₀ j hcov]
      dsimp only [uP,u]
      ring
    rw [hQ]
    exact critical_covariance_quadratic_positive_of_pitt H c hc hpitt uP hp hp0 a ha
  let a := actualGaussianNormalCoefficients ν
  let R := fun z : (J → ℝ) × ℝ => z.2-finiteGaussianPredictor a z.1
  let δ := literalAnchoredNearestPredecessor u
  change ν.map (gaussianInnovationShear (finiteGaussianPredictor a)) =
    (ν.map Prod.fst).prod (gaussianReal (∫ z, R z ∂ν) (Var[R;ν]).toNNReal) ∧
      c*δ^(2*H) ≤ Var[R;ν]
  refine ⟨actual_gaussian_solved_innovation_joint_law ν hdet,?_⟩
  rw [actual_anchored_split_residual_variance ξ H hH t i₀ j hcov a]
  exact hpitt u none (criticalInnovationWeights a) δ rfl
    (literal_anchored_nearest_nonneg u) (literal_anchored_nearest_le_origin u)
    (fun k hk => by
      cases k with
      | none => exact (hk rfl).elim
      | some k => exact literal_anchored_nearest_le_predecessor u k)

end
end CriticalRange
