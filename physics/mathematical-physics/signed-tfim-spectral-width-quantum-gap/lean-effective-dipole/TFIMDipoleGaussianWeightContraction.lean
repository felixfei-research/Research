import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace SignedTFIM
open scoped BigOperators
theorem gaussSmear_discrete_Jensen {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ι → ℝ) (v : ι → V) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i,p i ≤ 1) :
    ‖∑ i,p i • v i‖^2 ≤ ∑ i,p i*‖v i‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*‖v i‖)
  have he (i : ι) : Real.sqrt (p i) * (Real.sqrt (p i)*‖v i‖)=p i*‖v i‖ := by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hp i)]
  simp_rw [he,mul_pow,Real.sq_sqrt (hp _)] at h
  calc
    _ ≤ (∑ i,p i*‖v i‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      calc
        _ ≤ ∑ i, ‖p i • v i‖ := norm_sum_le _ _
        _ = _ := by simp_rw [norm_smul,Real.norm_of_nonneg (hp _)]
    _ ≤ (∑ i,p i) * ∑ i,p i*‖v i‖^2 := h
    _ ≤ _ := mul_le_of_le_one_left (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))) h1
#print axioms gaussSmear_discrete_Jensen
end SignedTFIM

namespace SignedTFIM
open MeasureTheory Set
open scoped RealInnerProductSpace
theorem gaussSmear_weighted_L2_integral {ι A V : Type*} [Fintype ι]
    [MeasurableSpace A] [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure A)
    (p : ι → A → ℝ) (v : ι → V) (m : ℝ)
    (hI : ∀ i, Integrable (p i) μ)
    (hP : ∀ x i, 0≤p i x) (h1 : ∀ x, ∑ i, p i x ≤ 1)
    (hM : ∀ i, ∫ x, p i x ∂μ = m) :
    ∃ h : MemLp (fun x => ∑ i, p i x • v i) 2 μ,
      (∫ x, ‖(∑ i, p i x • v i)‖^2 ∂μ) ≤ m * (∑ i, ‖v i‖^2) := by
  let F := fun x => ∑ i, p i x • v i
  let G := fun x => ∑ i, p i x * ‖v i‖^2
  have hA : AEStronglyMeasurable F μ := by
    exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hI i).aestronglyMeasurable.smul aestronglyMeasurable_const)
  have hG : Integrable G μ := integrable_finset_sum _ (fun i _ => (hI i).mul_const _)
  have hFG x : ‖F x‖^2 ≤ G x := gaussSmear_discrete_Jensen (fun i => p i x) v (hP x) (h1 x)
  have hF : Integrable (fun x => ‖F x‖^2) μ := hG.mono' (by simpa only [pow_two] using hA.norm.mul hA.norm)
    (ae_of_all _ (fun x => by simpa [Real.norm_of_nonneg (sq_nonneg ‖F x‖)] using hFG x))
  refine ⟨(memLp_two_iff_integrable_sq_norm hA).2 hF,?_⟩
  calc
    (∫ x, ‖F x‖^2 ∂μ) ≤ ∫ x, G x ∂μ := integral_mono hF hG hFG
    _ = _ := by unfold G; rw [integral_finset_sum _ (fun i _ => (hI i).mul_const _),Finset.mul_sum]
                simp_rw [integral_mul_const,hM]
#print axioms gaussSmear_weighted_L2_integral
end SignedTFIM

