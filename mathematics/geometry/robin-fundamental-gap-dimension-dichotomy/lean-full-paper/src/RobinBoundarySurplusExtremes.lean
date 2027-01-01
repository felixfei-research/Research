import RobinScaledSurplusCoefficient
import RobinLpAbsCauchy
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1000000
variable {X:Type*} [MeasurableSpace X]
theorem lp_trace_weighted_bound (μ:Measure X) (p:ℝ) (hp:0<p) (T B:Lp ℝ 2 μ) {C:ℝ} (hC:0≤C)
    (hT:p*‖T‖^2≤C) :
    |∫ z,B z*T z ∂μ|≤‖B‖*Real.sqrt (C/p) := by
  have H:=abs_integral_le_integral_abs (f:=fun z=>B z*T z) (μ:=μ)
  have hAbs:=lp_abs_cauchy μ B T
  have hN:‖T‖≤Real.sqrt (C/p):=(Real.le_sqrt (norm_nonneg _) (div_nonneg hC hp.le)).mpr
    ((le_div_iff₀ hp).mpr (by linarith only [hT]))
  exact H.trans (hAbs.trans (mul_le_mul_of_nonneg_left hN (norm_nonneg _)))
theorem trace_surplus_vanish_small {p:ℕ→ℝ} (hp:∀ n,0<p n) (hP:Tendsto p atTop (𝓝 0))
    (μ:Measure X) (T B:ℕ→Lp ℝ 2 μ) {C M:ℝ} (hC:0≤C) (hM:0≤M)
    (hT:∀ n,p n*‖T n‖^2≤C) (hB:∀ n,‖B n‖≤M*p n) :
    Tendsto (fun n=>∫ z,B n z*T n z ∂μ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp (hP.const_mul C)).const_mul M))
  intro n
  rw [Real.norm_eq_abs]
  have H:=lp_trace_weighted_bound μ (p n) (hp n) (T n) (B n) hC (hT n)
  have H':=mul_le_mul_of_nonneg_right (hB n) (Real.sqrt_nonneg (C/p n))
  have hEq:p n*Real.sqrt (C/p n)=Real.sqrt (C*p n):=by
    apply (sq_eq_sq₀ (mul_nonneg (hp n).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (div_nonneg hC (hp n).le),Real.sq_sqrt (mul_nonneg hC (hp n).le)]
    field_simp [(hp n).ne']
  exact H.trans (H'.trans_eq (by rw [mul_assoc,hEq]))
theorem trace_surplus_vanish_infty {p:ℕ→ℝ} (hp:∀ n,0<p n) (hP:Tendsto p atTop atTop)
    (μ:Measure X) (T B:ℕ→Lp ℝ 2 μ) {C M:ℝ} (hC:0≤C) (hM:0≤M)
    (hT:∀ n,p n*‖T n‖^2≤C) (hB:∀ n,‖B n‖≤M) :
    Tendsto (fun n=>∫ z,B n z*T n z ∂μ) atTop (𝓝 0) := by
  have hSmall:Tendsto (fun n=>C/p n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp hP).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ (by simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hSmall).const_mul M)
  intro n
  rw [Real.norm_eq_abs]
  exact (lp_trace_weighted_bound μ (p n) (hp n) (T n) (B n) hC (hT n)).trans
    (mul_le_mul_of_nonneg_right (hB n) (Real.sqrt_nonneg _))
#print axioms lp_trace_weighted_bound
#print axioms trace_surplus_vanish_small
#print axioms trace_surplus_vanish_infty
end RobinFull
