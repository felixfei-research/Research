import BBMPotterLaplace
import BBMMomentLimit
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent
noncomputable def criticalCost (L : ℝ→ℝ) (p x : ℝ) := ENNReal.ofReal (x^p/L (Real.log (Real.exp 1+x)))
noncomputable def mix (L : ℝ→ℝ) (d p x : ℝ) :=
  ∫⁻ δ in Ioc 0 d, ENNReal.ofReal (mixtureWeight L δ)*ENNReal.ofReal (x^(p-δ))

theorem actual_power_mixture {L : ℝ→ℝ} {d p x : ℝ} (hx : 0<x) :
    mix L d p x = ENNReal.ofReal (x^p)*laplaceKernel L d (Real.log x) := by
  unfold mix laplaceKernel
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 d) measurableSet_Ioc] with δ hδ
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  rw [mul_comm (ENNReal.ofReal (mixtureWeight L δ)),← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  congr 1
  rw [Real.rpow_sub hx, Real.rpow_def_of_pos hx δ, neg_mul, Real.exp_neg, mul_comm δ (Real.log x), div_eq_mul_inv]
  ring

theorem actual_tonelli_mix {A : Type*} [MeasurableSpace A] (m : Measure A) [SFinite m]
    {L : ℝ→ℝ} (hL : Measurable L) {d p : ℝ} {Y : A→ℝ} (hY : Measurable Y) :
    (∫⁻ y, mix L d p (Y y) ∂m) =
    ∫⁻ δ in Ioc 0 d, ENNReal.ofReal (mixtureWeight L δ)*
      (∫⁻ y, ENNReal.ofReal ((Y y)^(p-δ)) ∂m) := by
  unfold mix
  have hm : Measurable (Function.uncurry (fun y : A => fun δ : ℝ =>
    ENNReal.ofReal (mixtureWeight L δ)*ENNReal.ofReal (Y y^(p-δ)))) := by
    unfold Function.uncurry mixtureWeight
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro δ
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem actual_tonelli_time {L g : ℝ→ℝ} (hL : Measurable L) (hg : Measurable g) {d p : ℝ} :
    (∫⁻ δ in Ioc 0 d, ENNReal.ofReal (mixtureWeight L δ)*
      (∫⁻ s in Ioi 1, exponentWeight g (p-1-δ) s)) =
    ∫⁻ s in Ioi 1, exponentWeight g (p-1) s * laplaceKernel L d (g s) := by
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : Measurable (Function.uncurry (fun δ s : ℝ =>
    ENNReal.ofReal (mixtureWeight L δ)*exponentWeight g (p-1-δ) s)) := by
    unfold Function.uncurry mixtureWeight exponentWeight
    fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with s hs
  have hs0 : 0≤s := by linarith [show 1<s from hs]
  unfold laplaceKernel exponentWeight
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro δ
  rw [mul_comm (ENNReal.ofReal (mixtureWeight L δ)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs0 _) (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hs0 _) (Real.exp_pos _).le)]
  congr 1
  rw [show (p-1-δ)*g s=(p-1)*g s+ -(δ*g s) by ring, Real.exp_add, neg_mul]
  ring

end BBMConvergent
