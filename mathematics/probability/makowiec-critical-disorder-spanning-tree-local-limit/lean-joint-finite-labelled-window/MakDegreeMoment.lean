import MakCostTail
import Mathlib.Probability.Independence.Integration
open Finset MeasureTheory ProbabilityTheory
namespace MakWindow

variable {Ω E : Type*} [MeasurableSpace Ω] [Fintype E] [DecidableEq E]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A genuine finite collection of independent Bernoulli threshold indicators;
this is the second moment that controls high-degree deletions. -/
theorem finite_degree_second_moment (X : E → Ω → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hX : ∀ e, Measurable (X e))
    (hb : ∀ e ω, X e ω = 0 ∨ X e ω = 1)
    (hi : iIndepFun X μ) (hm : ∀ e, (∫ ω, X e ω ∂μ) = p) :
    (∫ ω, (∑ e : E, X e ω)^2 ∂μ) ≤ (Fintype.card E : ℝ)*p + ((Fintype.card E : ℝ)*p)^2 := by
  have hI (i j : E) : Integrable (fun ω => X i ω * X j ω) μ :=
    (integrable_const (1:ℝ)).mono' ((hX i).mul (hX j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rcases hb i ω with h|h <;> rcases hb j ω with h'|h' <;> simp [h,h'])
  have hd (i : E) : (∫ ω, X i ω * X i ω ∂μ) = p := by
    convert hm i using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by rcases hb i ω with h|h <;> simp [h]
  have ho (i j : E) (hij : i≠j) : (∫ ω, X i ω * X j ω ∂μ) = p^2 := by
    rw [(hi.indepFun hij).integral_fun_mul_eq_mul_integral (hX i).aestronglyMeasurable
      (hX j).aestronglyMeasurable, hm, hm, pow_two]
  have hEq (ω : Ω) : (∑ e : E, X e ω)^2 = ∑ i : E, ∑ j : E, X i ω * X j ω := by
    simp only [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hI i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hI _ j)]
  calc
    _ ≤ ∑ i : E, ∑ j : E, ((if i=j then p else 0) + p^2) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : i=j
      · subst j
        rw [hd,if_pos rfl]
        linarith [sq_nonneg p]
      · rw [ho i j h,if_neg h,zero_add]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
      ring

theorem degree_weight_tail (d D : ℝ) (hd : 0≤d) (hD : 0<D) :
    (if D < d then d else 0) ≤ d^2 / D := by
  split_ifs with h
  · apply (le_div_iff₀ hD).mpr
    nlinarith [mul_nonneg hd (show 0≤d-D from sub_nonneg.mpr h.le)]
  · positivity

end MakWindow
