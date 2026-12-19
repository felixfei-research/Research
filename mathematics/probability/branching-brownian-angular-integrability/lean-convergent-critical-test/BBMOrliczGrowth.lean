import BBMOrliczMix
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent

theorem kernel_zero_finite {L : ℝ→ℝ} {X b P d z : ℝ}
    (H : PotterControl L X b P) (hd : 0<d) (hdX : d*X≤1)
    (hzX : X≤z) (hz2 : 2≤d*z) : laplaceKernel L d 0≠⊤ := by
  have hz : 0<z := H.threshold.trans_le hzX
  have hl : 0<L z := H.positive _ hzX
  have h := (potter_laplace_two_sided H hd hdX hzX hz2).2
  have hfin : laplaceKernel L d z≠⊤ := by
    intro htop
    rw [htop,ENNReal.mul_top (by simp [hl])] at h
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (potterEnvelope_finite H.exponent)) (top_le_iff.1 h)
  have hi : laplaceKernel L d 0≤ENNReal.ofReal (Real.exp (d*z))*laplaceKernel L d z := by
    unfold laplaceKernel
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 d) measurableSet_Ioc] with δ hδ
    have hpos : X≤1/δ := (le_div_iff₀ hδ.1).2 (by nlinarith only [hdX,mul_le_mul_of_nonneg_left hδ.2 H.threshold.le])
    have hw : 0≤mixtureWeight L δ := by
      unfold mixtureWeight
      exact div_nonneg zero_le_one (mul_nonneg hδ.1.le (H.positive _ hpos).le)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc,← Real.exp_add]
    simp only [mul_zero, Real.exp_zero, one_mul]
    calc
      _ = 1*mixtureWeight L δ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_right hδ.2 hz.le])) hw
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hi

theorem cost_at_large_x {L : ℝ→ℝ} {X b P d p x : ℝ} (H : PotterControl L X b P)
    (hd : 0<d) (hdX : d*X≤1) (hx : 0<x)
    (hX : X≤Real.log x) (h2 : 2≤d*Real.log x)
    (hmono : ∀ u≥X, ∀v≥u, L u≤L v) :
    ENNReal.ofReal (Real.exp (-2)/(2*P))*criticalCost L p x ≤ mix L d p x := by
  have hlog : Real.log x≤Real.log (Real.exp 1+x) :=
    Real.log_le_log hx (by linarith [Real.exp_pos 1])
  have hl := H.positive _ hX
  have hls := H.positive _ (hX.trans hlog)
  have hp0 : 0≤x^p := Real.rpow_nonneg hx.le _
  have h1 := (potter_laplace_two_sided H hd hdX hX h2).1
  let c := ENNReal.ofReal (Real.exp (-2)/(2*P))
  let w := ENNReal.ofReal (x^p/L (Real.log x))
  have hprod : w*ENNReal.ofReal (L (Real.log x))=ENNReal.ofReal (x^p) := by
    dsimp [w]
    rw [← ENNReal.ofReal_mul (div_nonneg hp0 hl.le), div_mul_cancel₀ _ hl.ne']
  calc
    _ ≤ c*w := mul_le_mul_left' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left hp0 hl (hmono _ hX _ hlog))) _
    _ = w*c := mul_comm _ _
    _ ≤ w*(ENNReal.ofReal (L (Real.log x))*laplaceKernel L d (Real.log x)) :=
      mul_le_mul_left' h1 w
    _ = _ := by rw [← mul_assoc,hprod,actual_power_mixture (L:=L) (d:=d) (p:=p) hx]

end BBMConvergent
