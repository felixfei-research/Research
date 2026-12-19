import HardyFarChaos
open Set MeasureTheory
namespace HardyShortTime

/-- Unit-time far-tail decay from the first halving-time split. The three
    stochastic interfaces are the pre-hit path bound, the strong-Markov
    continuation estimate, and a Gaussian maximal bound. -/
theorem far_higher_chaos_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hit : Set Ω)
    (hhit : MeasurableSet hit) (hA : Integrable A μ)
    (hE : Integrable (fun ω => Real.exp (A ω)) μ)
    {r a C c K : ℝ} (hr : 0 < r) (hb : 4 * a^2 / r^2 ≤ 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hA0 : ∀ ω, 0 ≤ A ω)
    (hno : ∀ ω ∉ hit, A ω ≤ 4 * a^2 / r^2)
    (hmarkov : (∫ ω in hit, Real.exp (A ω) ∂μ) ≤ K * μ.real hit)
    (hmax : μ.real hit ≤ C * Real.exp (-(c * r^2))) :
    0 ≤ (∫ ω, Real.exp (A ω) ∂μ) - 1 - (∫ ω, A ω ∂μ) ∧
    (∫ ω, Real.exp (A ω) ∂μ) - 1 - (∫ ω, A ω ∂μ) ≤
      (16 * a^4 + 2 * K * C / c^2) / r^4 := by
  have hkin := far_higher_chaos_of_stopped_moment μ A hit hhit hA hE
    (show 0 ≤ 4*a^2/r^2 by positivity) hb hA0 hno
    (hmarkov.trans (mul_le_mul_of_nonneg_left hmax hK))
  refine ⟨hkin.1,hkin.2.trans ?_⟩
  have hcr : 0 < c*r^2 := by positivity
  have he : Real.exp (-(c*r^2)) ≤ 2/(c*r^2)^2 := by
    rw [Real.exp_neg]
    have ht : (c*r^2)^2/2 ≤ Real.exp (c*r^2) := by
      have hh := Real.sum_le_exp_of_nonneg hcr.le 3
      norm_num [Finset.sum_range_succ] at hh
      nlinarith
    rw [← one_div] 
    apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (c*r^2)^2)).2
    linarith
  calc
    _ ≤ (4*a^2/r^2)^2 + K*(C*(2/(c*r^2)^2)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hC) hK) _
    _ = _ := by field_simp; ring
end HardyShortTime
