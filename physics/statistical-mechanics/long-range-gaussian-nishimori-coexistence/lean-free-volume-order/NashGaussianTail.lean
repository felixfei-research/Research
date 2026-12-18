import NashProduct
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Integration

noncomputable section
namespace NishimoriOrder
open Finset ProbabilityTheory MeasureTheory Function
open scoped BigOperators NNReal ENNReal

variable {E : Type*} [Fintype E] [DecidableEq E]

def varianceScale (c : ℝ) : ℝ≥0 := ⟨c^2,sq_nonneg _⟩

theorem gaussian_centered_coefficient (m c : ℝ) :
    (gaussianReal m 1).map (fun x => c*(x-m)) = gaussianReal 0 (varianceScale c) := by
  let F (x : ℝ) := x-m
  let G (x : ℝ) := c*x
  have X : (gaussianReal m 1).map F=gaussianReal 0 1 := by
    unfold F
    rw [gaussianReal_map_sub_const,sub_self]
  have hF : Measurable F := measurable_id.sub_const _
  have hG : Measurable G := measurable_id.const_mul _
  rw [show (fun x => c*(x-m)) = G ∘ F by rfl,← Measure.map_map hG hF,X]
  unfold G
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  rfl

theorem gaussian_centered_hasSubg (m c : ℝ) :
    HasSubgaussianMGF (fun x => c*(x-m)) (varianceScale c) (gaussianReal m 1) := by
  have H : HasSubgaussianMGF id (varianceScale c) (gaussianReal 0 (varianceScale c)) := by
    refine ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => ?_⟩
    simp [mgf_id_gaussianReal]
  rw [← gaussian_centered_coefficient m c] at H
  exact H.of_map (Y:=fun x => c*(x-m)) ((measurable_id.sub_const _).const_mul _).aemeasurable

theorem gaussian_vector_subg (m c : E → ℝ) :
    HasSubgaussianMGF (fun y => ∑ e, c e*(y e-m e))
      (∑ e, varianceScale (c e)) (gaussianVector m) := by
  let F (e : E) (x : ℝ) := c e*(x-m e)
  have M (e : E) : Measurable (F e) := (measurable_id.sub_const _).const_mul _
  apply HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_pi (fun e => (M e).aemeasurable) :
      iIndepFun (fun e y => F e (y e)) (gaussianVector m))
  intro e _
  have X : (gaussianVector m).map (Function.eval e) = gaussianReal (m e) 1 := by
    unfold gaussianVector
    rw [Measure.pi_map_eval]
    simp only [measure_univ,Finset.prod_const_one,one_smul]
  have h := gaussian_centered_hasSubg (m e) (c e)
  change HasSubgaussianMGF (F e) _ _ at h
  rw [← X] at h
  exact h.of_map (μ:=gaussianVector m) (X:=F e) (Y:=Function.eval e) (measurable_pi_apply e).aemeasurable

/-- Conditional cross-edge tail once the past has fixed the edge coefficients:
the measure is the genuine fresh independent Gaussian product. -/
theorem actual_gaussian_wrong_sign (m c : E → ℝ)
    (hMean : 0≤∑ e, c e*m e) :
    (gaussianVector m).real {y | (∑ e, c e*y e)≤0} ≤
      Real.exp (-(∑ e, c e*m e)^2 / (2*(↑(∑ e, varianceScale (c e)) : ℝ))) := by
  have H := (gaussian_vector_subg m c).neg.measure_ge_le hMean
  have E : {y : E → ℝ | (∑ e, c e*y e)≤0} =
      {y | (∑ e, c e*m e) ≤ -(∑ e, c e*(y e-m e))} := by
    ext y
    simp only [Set.mem_setOf_eq]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    constructor <;> intro hh <;> linarith
  rw [E]
  exact H

#print axioms actual_gaussian_wrong_sign
