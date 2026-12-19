import HardyCanonicalPath
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace HardyCanonical

noncomputable def momentTerm (x : ℝ) (n : ℕ) : ℝ := x^n/(n.factorial:ℝ)

theorem integrate_nonnegative_series {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (G : Ω → ℝ) (hme : ∀ n, Measurable (f n))
    (hnon : ∀ n ω, 0 ≤ f n ω) (hG : Integrable G μ)
    (hS : ∀ ω, HasSum (fun n => f n ω) (G ω)) :
    HasSum (fun n => ∫ ω, f n ω ∂μ) (∫ ω, G ω ∂μ) := by
  have hG0 ω : 0 ≤ G ω := (hS ω).tsum_eq ▸ tsum_nonneg (fun n => hnon n ω)
  have hsumExp (ω : Ω) : (∑' n, ‖f n ω‖ₑ) = ENNReal.ofReal (G ω) := by
    have he (n : ℕ) : ‖f n ω‖ₑ = ENNReal.ofReal (f n ω) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hnon n ω)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hnon n ω) (hS ω).summable, (hS ω).tsum_eq]
  have hn (n : ℕ) : AEMeasurable (fun ω => ‖f n ω‖ₑ) μ := (hme n).enorm.aemeasurable
  have hsTop : (∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum hn]
    simp_rw [hsumExp]
    have h := (hasFiniteIntegral_iff_enorm.mp hG.2).ne
    rw [lintegral_enorm_of_nonneg (fun ω => hG0 ω)] at h
    exact h
  have hi := integral_tsum (fun n => (hme n).aestronglyMeasurable) hsTop
  have hpt : (fun ω => ∑' n, f n ω) = G := funext fun ω => (hS ω).tsum_eq
  rw [hpt] at hi
  have hFinite n : (∫⁻ ω, ‖f n ω‖ₑ ∂μ) ≠ ⊤ := by
    exact ne_top_of_le_ne_top hsTop (ENNReal.le_tsum n)
  have hInt n : Integrable (f n) μ := ⟨(hme n).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.2 ((lt_top_iff_ne_top).2 (hFinite n))⟩
  have hsN : Summable (fun n => ∫ ω, ‖f n ω‖ ∂μ) := by
    have hAE n : AEMeasurable (fun ω => ‖f n ω‖ₑ) μ := (hme n).enorm.aemeasurable
    have hId n : ENNReal.ofReal (∫ ω, ‖f n ω‖ ∂μ) = ∫⁻ ω, ‖f n ω‖ₑ ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal (hInt n).norm
        (Filter.Eventually.of_forall fun ω => norm_nonneg (f n ω))]
      simp only [ofReal_norm_eq_enorm]
    exact ENNReal.summable_toReal hsTop |>.congr
      (fun n => by rw [← hId n, ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg (f n ω))])
  have hs : Summable (fun n => ∫ ω, f n ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (hnon n))
      (fun n => le_trans (le_abs_self _) (abs_integral_le_integral_abs)) hsN
  exact hi.symm ▸ hs.hasSum

theorem expectation_exponential_series {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω)
    (hExp : Integrable (fun ω => Real.exp (A ω)) μ) :
    HasSum (fun n : ℕ => ∫ ω, momentTerm (A ω) n ∂μ) (∫ ω, Real.exp (A ω) ∂μ) := by
  let f := fun n (ω : Ω) => momentTerm (A ω) n
  have hme (n : ℕ) : Measurable (f n) := (hA.pow_const n).div_const _
  have hnon n ω : 0 ≤ f n ω := by have h := hA0 ω; dsimp [f,momentTerm]; positivity
  have hS ω : HasSum (fun n => f n ω) (Real.exp (A ω)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℝ) (A ω)
  exact integrate_nonnegative_series μ f (fun ω => Real.exp (A ω)) hme hnon hExp hS

theorem same_path_higher_exponential_sum {d : ℕ} (μ : Measure (WienerPath d))
    [IsProbabilityMeasure μ] (a t : ℝ) (z : Space d)
    (hE : Integrable (fun ω => Real.exp (sameAction a t z ω)) μ) :
    HasSum (fun n : ℕ => ∫ ω, momentTerm (sameAction a t z ω) (n+2) ∂μ)
      (exponentialMean μ a t z - 1 - firstMean μ a t z) := by
  let A := sameAction a t z
  have hA : Measurable A :=
    ((exposure_measurable d a).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_toReal
  have hh := expectation_exponential_series μ A hA (fun _ => ENNReal.toReal_nonneg) hE
  have hs : Summable (fun n : ℕ => ∫ ω, momentTerm (A ω) (n+2) ∂μ) :=
    hh.summable.comp_injective (add_left_injective (2:ℕ))
  have hs2 := hs.hasSum
  have hEq := hh.summable.sum_add_tsum_nat_add 2
  have hTot := hh.tsum_eq
  rw [hTot, Finset.sum_range_succ, Finset.sum_range_one] at hEq
  have h0 : (∫ ω, momentTerm (A ω) 0 ∂μ) = 1 := by simp [momentTerm]
  have h1 : (∫ ω, momentTerm (A ω) 1 ∂μ) = firstMean μ a t z := by simp [momentTerm,firstMean,A]
  rw [h0,h1] at hEq
  change _ + _ = exponentialMean μ a t z at hEq
  have he : (∑' n : ℕ, ∫ ω, momentTerm (A ω) (n+2) ∂μ) =
      exponentialMean μ a t z - 1 - firstMean μ a t z := by linarith
  exact he ▸ hs2

end HardyCanonical
