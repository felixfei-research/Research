import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Tactic.Ring

/-! Finite Gaussian regression law from genuine joint Gaussianity and
the normal equations. The predictor is a continuous linear map, but no
independence or conditional translated Gaussian law is supplied. The
proposition deliberately does not assert that strong local
nondeterminism has already given the needed variance lower bound. -/

open Set MeasureTheory ProbabilityTheory Function Complex
open scoped ENNReal NNReal BigOperators ProbabilityTheory
namespace CriticalRange
noncomputable section

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

/-- Orthogonality of actual continuous linear observations in the two
blocks forces equality with the product of the two actual marginals.
Proof by exact characteristic-functional factorization. -/
theorem gaussian_blocks_product_from_zero_covariance (ξ : Measure (E × F)) [IsGaussian ξ]
    (hcross : ∀ (l : StrongDual ℝ E) (r : StrongDual ℝ F),
      cov[l ∘ Prod.fst, r ∘ Prod.snd; ξ] = 0) :
    ξ = (ξ.map Prod.fst).prod (ξ.map Prod.snd) := by
  let A := ContinuousLinearMap.fst ℝ E F
  let B := ContinuousLinearMap.snd ℝ E F
  change ξ = (ξ.map A).prod (ξ.map B)
  letI : IsGaussian (ξ.map A) := isGaussian_map A
  letI : IsGaussian (ξ.map B) := isGaussian_map B
  apply charFunDual_eq_prod_iff.mp
  intro L
  let a : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E F)
  let b : StrongDual ℝ F := L.comp (ContinuousLinearMap.inr ℝ E F)
  let X : StrongDual ℝ (E × F) := a.comp A
  let Y : StrongDual ℝ (E × F) := b.comp B
  have hsum : (L : E × F → ℝ) = (X : E × F → ℝ) + (Y : E × F → ℝ) := by
    funext x
    change L x = L (x.1,0) + L (0,x.2)
    have hs : (x.1,0) + (0,x.2) = x := by
      exact Prod.ext (add_zero _) (zero_add _)
    exact (congrArg (fun z : E × F => L z) hs).symm.trans (L.map_add _ _)
  have hμA : (∫ x, a x ∂ξ.map A) = ∫ x, X x ∂ξ := by
    exact integral_map A.continuous.measurable.aemeasurable (by fun_prop)
  have hμB : (∫ x, b x ∂ξ.map B) = ∫ x, Y x ∂ξ := by
    exact integral_map B.continuous.measurable.aemeasurable (by fun_prop)
  have hm : (∫ x, L x ∂ξ) = (∫ x, a x ∂ξ.map A) + (∫ x, b x ∂ξ.map B) := by
    rw [hμA,hμB,hsum]
    exact integral_add (IsGaussian.integrable_dual ξ X) (IsGaussian.integrable_dual ξ Y)
  have hvA : Var[a; ξ.map A] = Var[X; ξ] :=
    variance_map (by fun_prop) A.continuous.measurable.aemeasurable
  have hvB : Var[b; ξ.map B] = Var[Y; ξ] :=
    variance_map (by fun_prop) B.continuous.measurable.aemeasurable
  have hz : cov[X,Y; ξ] = 0 := hcross a b
  have hv : Var[L; ξ] = Var[a; ξ.map A] + Var[b; ξ.map B] := by
    rw [hvA,hvB,hsum,variance_add (IsGaussian.memLp_dual ξ X 2 (by simp))
      (IsGaussian.memLp_dual ξ Y 2 (by simp)),hz,mul_zero,add_zero]
  change charFunDual ξ L = charFunDual (ξ.map A) a * charFunDual (ξ.map B) b
  rw [IsGaussian.charFunDual_eq,IsGaussian.charFunDual_eq (μ:=ξ.map A),
    IsGaussian.charFunDual_eq (μ:=ξ.map B),← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [integral_complex_ofReal]
  rw [hm,hv]
  push_cast
  ring

/-- The exact shear from observations and response to observations and
the residual of a given linear predictor. -/
def gaussianInnovationShear (a : E →L[ℝ] ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod
    ((ContinuousLinearMap.snd ℝ E ℝ)-a.comp (ContinuousLinearMap.fst ℝ E ℝ))

theorem gaussianInnovationShear_apply (a : E →L[ℝ] ℝ) (x : E × ℝ) :
    gaussianInnovationShear a x = (x.1,x.2-a x.1) := rfl

private theorem scalar_dual_eval (r : StrongDual ℝ ℝ) (x : ℝ) : r x = r 1 * x := by
  calc
    r x = r (x • (1:ℝ)) := by simp [smul_eq_mul]
    _ = r 1 * x := by rw [map_smul,smul_eq_mul,mul_comm]

/-- Actual joint law of a Gaussian predictor residual and its joint
finite predecessor block, assuming only the regression normal
equations, not an independence hypothesis or a density formula. -/
theorem gaussian_linear_innovation_joint_law (ξ : Measure (E × ℝ)) [IsGaussian ξ]
    (a : E →L[ℝ] ℝ)
    (horth : ∀ l : StrongDual ℝ E,
      cov[l ∘ Prod.fst,(fun x : E × ℝ => x.2-a x.1); ξ] = 0) :
    ξ.map (gaussianInnovationShear a) =
      (ξ.map Prod.fst).prod (gaussianReal
        (∫ x, x.2-a x.1 ∂ξ) (Var[(fun x : E × ℝ => x.2-a x.1); ξ]).toNNReal) := by
  let A := gaussianInnovationShear a
  let ν := ξ.map A
  letI : IsGaussian ν := isGaussian_map A
  have hzero : ∀ (l : StrongDual ℝ E) (r : StrongDual ℝ ℝ),
      cov[l ∘ Prod.fst,r ∘ Prod.snd; ν] = 0 := by
    intro l r
    rw [show ν = ξ.map A from rfl,
      covariance_map (by fun_prop) (by fun_prop) A.continuous.measurable.aemeasurable]
    have hl : (l ∘ Prod.fst) ∘ A = l ∘ Prod.fst := by funext x; rfl
    have hr : (r ∘ Prod.snd) ∘ A = fun x : E × ℝ => r 1 * (x.2-a x.1) := by
      funext x
      exact scalar_dual_eval r (x.2-a x.1)
    rw [hl,hr,covariance_mul_right,horth,mul_zero]
  have hfirst : ν.map Prod.fst = ξ.map Prod.fst := by
    rw [show ν = ξ.map A from rfl,Measure.map_map measurable_fst A.continuous.measurable]
    rfl
  have hlast : ν.map Prod.snd = gaussianReal
      (∫ x, x.2-a x.1 ∂ξ) (Var[(fun x : E × ℝ => x.2-a x.1); ξ]).toNNReal := by
    let L : StrongDual ℝ (E × ℝ) := ContinuousLinearMap.snd ℝ E ℝ
    change ν.map L = _
    rw [IsGaussian.map_eq_gaussianReal]
    have Hm : (∫ x, L x ∂ν) = ∫ x, x.2-a x.1 ∂ξ :=
      integral_map A.continuous.measurable.aemeasurable (by fun_prop)
    have Hv : Var[L; ν] = Var[(fun x : E × ℝ => x.2-a x.1); ξ] :=
      variance_map (by fun_prop) A.continuous.measurable.aemeasurable
    rw [Hm,Hv]
  change ν = _
  rw [gaussian_blocks_product_from_zero_covariance ν hzero,hfirst,hlast]

end
end CriticalRange
