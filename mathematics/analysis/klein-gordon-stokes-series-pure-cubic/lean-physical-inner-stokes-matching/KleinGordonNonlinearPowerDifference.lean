import KleinGordonWienerOscillatorInverse

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem wiener_positive_power_norm (v : Wiener) (r : ℝ) (hr : 0≤r)
    (hv : ‖v‖≤r) : ∀ n : ℕ, ‖wienerPowerPositive v (n+1)‖≤r^(n+1) := by
  intro n
  induction n with
  | zero => simpa [wienerPowerPositive] using hv
  | succ n ih =>
    change ‖wienerConvolution v (wienerPowerPositive v (n+1))‖≤r^(n+1+1)
    refine (wienerConvolution_norm_le _ _).trans ?_
    rw [pow_succ,mul_comm (r^(n+1)) r]
    exact mul_le_mul hv ih (norm_nonneg _) hr

/-- The all-orders nonlinear Lipschitz loss is uniform in Fourier index. -/
theorem wiener_positive_power_difference (v w : Wiener) (r : ℝ) (hr : 0≤r)
    (hv : ‖v‖≤r) (hw : ‖w‖≤r) : ∀ n : ℕ,
    ‖wienerPowerPositive v (n+1)-wienerPowerPositive w (n+1)‖≤
      (n+1:ℝ)*r^n*‖v-w‖ := by
  intro n
  induction n with
  | zero => simp [wienerPowerPositive]
  | succ n ih =>
    change ‖wienerConvolution v (wienerPowerPositive v (n+1))-
      wienerConvolution w (wienerPowerPositive w (n+1))‖≤_
    have hsub : wienerConvolution v (wienerPowerPositive v (n+1))-
        wienerConvolution w (wienerPowerPositive w (n+1)) =
        wienerConvolution (v-w) (wienerPowerPositive v (n+1))+
        wienerConvolution w (wienerPowerPositive v (n+1)-wienerPowerPositive w (n+1)) := by
      change wienerConvolutionCLM v (wienerPowerPositive v (n+1))-
        wienerConvolutionCLM w (wienerPowerPositive w (n+1)) = _
      rw [←wienerConvolutionCLM_apply,←wienerConvolutionCLM_apply,map_sub,ContinuousLinearMap.sub_apply,map_sub]
      abel
    rw [hsub]
    refine (norm_add_le _ _).trans ((add_le_add (wienerConvolution_norm_le _ _)
      (wienerConvolution_norm_le _ _)).trans ?_)
    calc
      _ ≤ ‖v-w‖*r^(n+1)+r*((n+1:ℝ)*r^n*‖v-w‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (wiener_positive_power_norm v r hr hv n) (norm_nonneg _))
          (mul_le_mul hw ih (norm_nonneg _) hr)
      _ = _ := by push_cast; rw [pow_succ]; ring

end KGActual
#print axioms KGActual.wiener_positive_power_difference
