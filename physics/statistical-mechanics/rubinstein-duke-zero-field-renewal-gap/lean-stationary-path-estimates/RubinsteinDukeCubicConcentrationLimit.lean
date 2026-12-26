import RubinsteinDukeCubicPathConcentration
import Mathlib.Analysis.SpecialFunctions.Exp

open Finset Filter
open scoped BigOperators Topology
namespace RubinsteinDuke

theorem rdPoissonHit_nonnegative (n : ℕ) (d lam : ℝ) (hd : 0 ≤ d) (hlam : 0 ≤ lam)
    (bad : Finset (Fin (n+1)) → Prop) [DecidablePred bad] :
    0 ≤ rdPoissonHit n d lam bad := by
  unfold rdPoissonHit
  exact tsum_nonneg (fun k => mul_nonneg (rdPoissonMass_nonnegative lam hlam k)
    (rd_stationary_hit_probability_bounds n d hd bad k).1)

theorem rd_cubic_time_concentration_polynomial_exp (n : ℕ) (hn : 1 ≤ n) (d ε T : ℝ)
    (hd : 0 ≤ d) (hε : 0 < ε) (hT : 0 ≤ T) :
    rdPoissonHit n d (rdAttemptTotalRate n d*(((n:ℝ)+1)^3*T)) (rdBadConfiguration n d ε) ≤
      (6*(1+(1+2*(2*d+1))*T))*((n:ℝ)+1)^4*
      Real.exp (-(rdConcentrationParameter ε*ε/4)*((n:ℝ)+1)) := by
  let N := (n:ℝ)+1
  let C := 1+2*(2*d+1)
  have hN : 1 ≤ N := by unfold N; simp
  have hN' : 0 ≤ N := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have hrate : rdAttemptTotalRate n d ≤ C*N := by
    unfold rdAttemptTotalRate C N
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (show 0 ≤ d by positivity)]
  have hp : 1+rdAttemptTotalRate n d*(N^3*T) ≤ (1+C*T)*N^4 := by
    have h := mul_le_mul_of_nonneg_right hrate (mul_nonneg (pow_nonneg hN' 3) hT)
    have hN4 : 1 ≤ N^4 := one_le_pow₀ hN
    nlinarith only [h,hN4]
  refine (rd_actual_time_concentration n hn d ε T hd hε hT).trans ?_
  change (1+rdAttemptTotalRate n d*(N^3*T))*6*Real.exp (-(rdConcentrationParameter ε*ε/4)*N) ≤
    (6*(1+C*T))*N^4*Real.exp (-(rdConcentrationParameter ε*ε/4)*N)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith only [hp]

/-- Exponential stationary cubic-horizon concentration beats the polynomial attempt
count and tends to zero as the native chain length grows. -/
theorem rd_actual_cubic_path_concentration_tends_zero (d ε T : ℝ)
    (hd : 0 ≤ d) (hε : 0 < ε) (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ => rdPoissonHit n d (rdAttemptTotalRate n d*(((n:ℝ)+1)^3*T))
      (rdBadConfiguration n d ε)) atTop (𝓝 0) := by
  let c := rdConcentrationParameter ε*ε/4
  let C := (6*(1+(1+2*(2*d+1))*T))
  have hc : 0 < c := by
    have h := rdConcentrationParameter_pos ε hε
    unfold c
    positivity
  have hbound : Tendsto (fun n : ℕ => C*((n:ℝ)+1)^4*Real.exp (-c*((n:ℝ)+1))) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hcn : Tendsto (fun n : ℕ => c*((n:ℝ)+1)) atTop atTop := hn.const_mul_atTop hc
    have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hcn
    have hh' := hh.const_mul (C/c^4)
    rw [mul_zero] at hh'
    apply hh'.congr
    intro n
    change C/c^4*( (c*((n:ℝ)+1))^4 * Real.exp (-(c*((n:ℝ)+1)))) =
      C*((n:ℝ)+1)^4*Real.exp (-c*((n:ℝ)+1))
    rw [show -(c*((n:ℝ)+1)) = -c*((n:ℝ)+1) by ring]
    field_simp
  apply squeeze_zero' _ _ hbound
  · filter_upwards with n
    exact rdPoissonHit_nonnegative n d _ hd (mul_nonneg (rdAttemptTotalRate_pos n d hd).le (by positivity)) _
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact rd_cubic_time_concentration_polynomial_exp n hn d ε T hd hε hT

/-- The actual current increment at each attempt is uniformly bounded before
normalization; microscopic end resistance is no larger than one for d>=0. -/
theorem rdAttemptRawIncrement_abs_le_one (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset (Fin (n+1))) (a : RDAttempt n) :
    |rdAttemptRawIncrement d S a| ≤ 1 := by
  have hk : 0 < 2*d+1 := by positivity
  have hk1 : 1 ≤ 2*d+1 := by linarith
  have hdiv : |(1:ℝ)/(2*d+1)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ hk).mpr (by simpa using hk1)
  cases a with
  | inl i =>
    simp only [rdAttemptRawIncrement,indicatorAt]
    by_cases h : i.castSucc∈S <;> by_cases h' : i.succ∈S <;> norm_num [h,h']
  | inr i =>
    fin_cases i <;> simp [rdAttemptRawIncrement,indicatorAt]
    all_goals split_ifs <;> simp_all [abs_div,abs_of_pos hk]

theorem rd_scaled_current_jump_bound (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d)
    (S : Finset (Fin (n+1))) (a : RDAttempt n) :
    |rdAttemptCurrentIncrement d S a/((n:ℝ)+1)| ≤ 2/((n:ℝ)+1)^2 := by
  let R := (n:ℝ)+2/(2*d+1)
  let N := (n:ℝ)+1
  have hR : 0 < R := by unfold R; positivity
  have hN : 0 < N := by unfold N; positivity
  have hlarge : N/2 ≤ R := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 ≤ 2/(2*d+1) := by positivity
    unfold N R
    linarith
  change |rdAttemptRawIncrement d S a/R/N| ≤ 2/N^2
  rw [div_div,abs_div,abs_of_pos (mul_pos hR hN)]
  refine (div_le_div_of_nonneg_right (rdAttemptRawIncrement_abs_le_one n d hd S a) (mul_pos hR hN).le).trans ?_
  apply (div_le_div_iff₀ (mul_pos hR hN) (sq_pos_of_pos hN)).mpr
  nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hlarge)]

end RubinsteinDuke

#print axioms RubinsteinDuke.rd_cubic_time_concentration_polynomial_exp
#print axioms RubinsteinDuke.rd_actual_cubic_path_concentration_tends_zero
#print axioms RubinsteinDuke.rd_scaled_current_jump_bound
