import HardyBesselMoment

open Set MeasureTheory
namespace HardyShortTime
/-- The post-hit conditional integrand is bounded using the literal BES(2)
Gaussian formula at the stopped radius, not an asserted continuation bound.
The time-indexed shifted Gaussian law and the exact stopped factorization
are the named ground transform and strong Markov interfaces. -/
theorem stopped_ground_transform_bound
    {Ω Γ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (A P M : Ω → ℝ) (G : Ω → Γ → E) (z : Ω → E) (hit : Set Ω)
    (hh : MeasurableSet hit)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hz : ∀ ω ∈ hit, 1 ≤ ‖z ω‖)
    (hp : ∀ ω ∈ hit, P ω ≤ 1)
    (hG : ∀ ω ∈ hit, Integrable (fun γ => ‖G ω γ‖^a) ν)
    (hZ : ∀ ω ∈ hit, Integrable (fun γ => ‖z ω + G ω γ‖^a) ν)
    (hGB : ∀ ω ∈ hit, (∫ γ, ‖G ω γ‖^a ∂ν) ≤ B)
    (hbes : ∀ ω ∈ hit, M ω = (‖z ω‖^a)⁻¹ * (∫ γ, ‖z ω+G ω γ‖^a ∂ν))
    (hmarkov : (∫ ω in hit, Real.exp (A ω) ∂μ) =
      ∫ ω in hit, Real.exp (P ω) * M ω ∂μ)
    (hint : IntegrableOn (fun ω => Real.exp (P ω) * M ω) hit μ) :
    (∫ ω in hit, Real.exp (A ω) ∂μ) ≤
      (Real.exp 1 * (2^a*(1+B))) * μ.real hit := by
  let K : ℝ := Real.exp 1 * (2^a*(1+B))
  have hpt : ∀ ω ∈ hit, Real.exp (P ω) * M ω ≤ K := by
    intro ω hw
    have hz0 : 0 < ‖z ω‖ := lt_of_lt_of_le zero_lt_one (hz ω hw)
    have hz1 : 1 ≤ ‖z ω‖^a := by
      simpa using Real.rpow_le_rpow (show (0:ℝ) ≤ 1 by norm_num) (hz ω hw) ha.le
    have hinv : (‖z ω‖^a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
    have hm := bessel2_ground_moment ν (G ω) (z ω) ha hB hz0
      (hG ω hw) (hZ ω hw) (hGB ω hw)
    have hm' : M ω ≤ 2^a*(1+B) := by
      rw [hbes ω hw]
      apply hm.trans
      gcongr
      exact mul_le_of_le_one_left hB hinv
    have hnon : 0 ≤ 2^a*(1+B) := by positivity
    exact (mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hp ω hw)) hnon)
  rw [hmarkov]
  calc
    _ ≤ ∫ _ω in hit, K ∂μ :=
      setIntegral_mono_on hint (integrable_const _).integrableOn hh hpt
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
end HardyShortTime
