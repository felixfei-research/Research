import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Exact anchor reduction for the finite sample of an actual Gaussian
field. The anchored vector is the true pushforward of the original
Gaussian law. Its covariance and all linear residual variances are
computed from the given isotropic fBM covariance; they are not assigned
ad hoc to an innovation law. A quantitative SLND inequality and the
conditional event recursion are subsequent steps. -/

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

namespace CriticalRange
noncomputable section

def isotropicFBMCovariance {V : Type*} [NormedAddCommGroup V]
    (H : ℝ) (s t : V) : ℝ :=
  (‖s‖ ^ (2*H) + ‖t‖ ^ (2*H) - ‖s-t‖ ^ (2*H))/2

/-- Exact finite-dimensional stationarity identity for the target
covariance, not a stationarity assumption on the sampled measure. -/
theorem isotropic_covariance_after_anchor {V : Type*} [NormedAddCommGroup V]
    (H : ℝ) (hH : 0 < H) (s t u : V) :
    isotropicFBMCovariance H s t - isotropicFBMCovariance H s u -
      isotropicFBMCovariance H u t + isotropicFBMCovariance H u u =
      isotropicFBMCovariance H (s-u) (t-u) := by
  have hn : 2*H ≠ 0 := (mul_pos (by norm_num) hH).ne'
  have hdiff : s-u-(t-u)=s-t := by abel
  have hswap : ‖u-t‖ = ‖t-u‖ := norm_sub_rev _ _
  unfold isotropicFBMCovariance
  rw [hdiff,hswap,sub_self,norm_zero,Real.zero_rpow hn]
  ring

variable {I J : Type*} [Fintype I] [Fintype J]

private def realCoordinate {K : Type*} (i : K) : (K → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private theorem realCoordinate_continuous {K : Type*} (i : K) :
    Continuous (fun x : K → ℝ => x i) :=
  (realCoordinate i).continuous

def gaussianAnchorMap (i₀ : I) (j : J → I) :
    (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi (fun u => realCoordinate (j u) - realCoordinate i₀)

@[simp] theorem gaussianAnchorMap_apply (i₀ : I) (j : J → I) (x : I → ℝ) (u : J) :
    gaussianAnchorMap i₀ j x u = x (j u) - x i₀ := rfl

def actualAnchoredSampleLaw (ξ : Measure (I → ℝ)) (i₀ : I) (j : J → I) :
    Measure (J → ℝ) := ξ.map (gaussianAnchorMap i₀ j)

instance actualAnchoredSampleLaw_gaussian (ξ : Measure (I → ℝ)) [IsGaussian ξ]
    (i₀ : I) (j : J → I) : IsGaussian (actualAnchoredSampleLaw ξ i₀ j) :=
  isGaussian_map (gaussianAnchorMap i₀ j)

private theorem coordinate_memLp {K : Type*} [Fintype K] (ξ : Measure (K → ℝ))
    [IsGaussian ξ] (i : K) : MemLp (fun x : K → ℝ => x i) 2 ξ :=
  IsGaussian.memLp_dual ξ (ContinuousLinearMap.proj i) 2 (by norm_num)

/-- Centering is preserved by the actual anchor pushforward. -/
theorem actual_anchored_gaussian_mean_zero (ξ : Measure (I → ℝ)) [IsGaussian ξ]
    (i₀ : I) (j : J → I) (h : ∀ i : I, (∫ x, x i ∂ξ) = 0) (u : J) :
    (∫ x, x u ∂(actualAnchoredSampleLaw ξ i₀ j)) = 0 := by
  change (∫ x, x u ∂(ξ.map (gaussianAnchorMap i₀ j))) = _
  rw [integral_map (gaussianAnchorMap i₀ j).continuous.measurable.aemeasurable
    (realCoordinate_continuous u).measurable.aestronglyMeasurable]
  simp only [gaussianAnchorMap_apply]
  have hi (i : I) : Integrable (fun x : I → ℝ => x i) ξ :=
    IsGaussian.integrable_dual ξ (realCoordinate i)
  rw [integral_sub (hi (j u)) (hi i₀),h,h,sub_self]

/-- The covariance of the actual anchored law is the stated fractional
Brownian covariance at the actual shifted times, for every pair. -/
theorem actual_anchored_gaussian_covariance {V : Type*} [NormedAddCommGroup V]
    (ξ : Measure (I → ℝ)) [IsGaussian ξ] (H : ℝ) (hH : 0 < H) (t : I → V)
    (i₀ : I) (j : J → I)
    (h : ∀ a b : I, cov[(fun x : I → ℝ => x a),(fun x : I → ℝ => x b); ξ] =
      isotropicFBMCovariance H (t a) (t b)) (u v : J) :
    cov[(fun x : J → ℝ => x u),(fun x : J → ℝ => x v); actualAnchoredSampleLaw ξ i₀ j] =
      isotropicFBMCovariance H (t (j u)-t i₀) (t (j v)-t i₀) := by
  unfold actualAnchoredSampleLaw
  rw [covariance_map_fun (realCoordinate_continuous u).measurable.aestronglyMeasurable
    (realCoordinate_continuous v).measurable.aestronglyMeasurable
    (gaussianAnchorMap i₀ j).continuous.measurable.aemeasurable]
  simp only [gaussianAnchorMap_apply]
  let A : (I → ℝ) → ℝ := fun x => x (j u)
  let B : (I → ℝ) → ℝ := fun x => x (j v)
  let C : (I → ℝ) → ℝ := fun x => x i₀
  change cov[A-C,B-C; ξ] = _
  have hA : MemLp A 2 ξ := coordinate_memLp ξ (j u)
  have hB : MemLp B 2 ξ := coordinate_memLp ξ (j v)
  have hC : MemLp C 2 ξ := coordinate_memLp ξ i₀
  rw [covariance_sub_left hA hC (hB.sub hC),covariance_sub_right hA hB hC,
    covariance_sub_right hC hB hC]
  dsimp only [A,B,C]
  simp only [h]
  rw [← isotropic_covariance_after_anchor H hH (t (j u)) (t (j v)) (t i₀)] <;> ring

/-- The same transported finite covariance controls every true linear
residual variance, including the predictors used by SLND. No Gaussian
or variance lower bound for a separately fabricated residual is used. -/
theorem actual_anchored_linear_residual_variance {V : Type*} [NormedAddCommGroup V]
    (ξ : Measure (I → ℝ)) [IsGaussian ξ] (H : ℝ) (hH : 0 < H) (t : I → V)
    (i₀ : I) (j : J → I)
    (h : ∀ a b : I, cov[(fun x : I → ℝ => x a),(fun x : I → ℝ => x b); ξ] =
      isotropicFBMCovariance H (t a) (t b)) (a : J → ℝ) :
    Var[(fun x : J → ℝ => ∑ i, a i * x i); actualAnchoredSampleLaw ξ i₀ j] =
      ∑ u, ∑ v, a u*a v*isotropicFBMCovariance H (t (j u)-t i₀) (t (j v)-t i₀) := by
  let ν := actualAnchoredSampleLaw ξ i₀ j
  letI : IsGaussian ν := actualAnchoredSampleLaw_gaussian ξ i₀ j
  have hm (i : J) : MemLp (fun x : J → ℝ => a i*x i) 2 ν := by
    exact (coordinate_memLp ν i).const_mul (a i)
  have hsumC : Continuous (fun x : J → ℝ => ∑ i, a i*x i) :=
    continuous_finset_sum _ (fun i _ => continuous_const.mul (realCoordinate_continuous i))
  have hsum : AEMeasurable (fun x : J → ℝ => ∑ i, a i*x i) ν :=
    hsumC.measurable.aemeasurable
  have hcov (u v : J) :
      cov[(fun x : J → ℝ => x u),(fun x : J → ℝ => x v); ν] =
        isotropicFBMCovariance H (t (j u)-t i₀) (t (j v)-t i₀) :=
    actual_anchored_gaussian_covariance ξ H hH t i₀ j h u v
  rw [← covariance_self hsum,covariance_fun_sum_fun_sum hm hm]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [covariance_mul_left,covariance_mul_right,hcov] <;> ring

end
end CriticalRange
