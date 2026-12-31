import VBPushforward
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroCollapse VirasoroDistance

theorem vb_norm_add_sq (z w : ℂ) : ‖z+w‖^2≤2*(‖z‖^2+‖w‖^2) := by
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2
  nlinarith only [H,sq_nonneg (‖z‖-‖w‖)]

theorem vb_push_energy (g : SmoothLift) :
    ∃ K : ℝ,0≤K ∧ ∀ (f : ℝ→ℂ), ContDiff ℝ ∞ f → Periodic f period →
      normSq 0 (vbPush g f)≤ENNReal.ofReal K*normSq 0 f ∧
      normSq 1 (vbPush g f)≤ENNReal.ofReal K*normSq 1 f := by
  obtain ⟨C,hC,hC'⟩ := vb_push_bounds g
  have hCp : 0<C := by linarith
  let K := 3*C^3
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro f hs hp
  have ht := vb_push_smooth g hs
  have htp := vb_push_periodic g hp
  have hd := hs.continuous_deriv (by simp)
  have hdp := vb_deriv_periodic (hs.differentiable (by simp)) hp
  have htd := ht.continuous_deriv (by simp)
  have htdp := vb_deriv_periodic (ht.differentiable (by simp)) htp
  have hL2 : vbL2 (vbPush g f)≤ C^3*vbL2 f := by
    rw [vb_L2_pullback g ht.continuous htp]
    unfold vbL2
    rw [←mul_div_assoc,←intervalIntegral.integral_const_mul]
    apply div_le_div_of_nonneg_right _ period_pos.le
    apply intervalIntegral.integral_mono_on period_pos.le
      ((ht.continuous.comp g.smooth.continuous).norm.pow 2 |>.mul g.jac_cont |>.intervalIntegrable ..)
      ((continuous_const.mul (hs.continuous.norm.pow 2)).intervalIntegrable ..)
    intro x hx
    simp only [Function.comp_apply]
    rw [vb_push_on_lift,norm_mul,Complex.norm_real,Real.norm_of_nonneg (g.jacPos x).le,mul_pow]
    have hj := (hC' x hx).1
    calc
      _ = (deriv g.f x)^3*‖f x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (g.jacPos x).le hj _) (sq_nonneg _)
  have hD : vbL2 (deriv (vbPush g f))≤2*C*(vbL2 (deriv f)+C^2*vbL2 f) := by
    rw [vb_L2_pullback g htd htdp]
    unfold vbL2
    rw [←mul_div_assoc,←add_div,←mul_div_assoc,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (hd.norm.pow 2 |>.intervalIntegrable ..)
      ((continuous_const.mul (hs.continuous.norm.pow 2)).intervalIntegrable ..),←intervalIntegral.integral_const_mul]
    apply div_le_div_of_nonneg_right _ period_pos.le
    apply intervalIntegral.integral_mono_on period_pos.le
      ((htd.comp g.smooth.continuous).norm.pow 2 |>.mul g.jac_cont |>.intervalIntegrable ..)
      ((continuous_const.mul ((hd.norm.pow 2).add (continuous_const.mul (hs.continuous.norm.pow 2)))).intervalIntegrable ..)
    intro x hx
    simp only [Function.comp_apply]
    rw [vb_push_deriv_on_lift g hs]
    have H := vb_norm_add_sq (deriv f x) ((↑(deriv (deriv g.f) x / deriv g.f x):ℂ)*f x)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow] at H
    have hratio := pow_le_pow_left₀ (abs_nonneg _) (hC' x hx).2 2
    have Hb : 2*(‖deriv f x‖^2+|deriv (deriv g.f) x / deriv g.f x|^2*‖f x‖^2)≤
      2*(‖deriv f x‖^2+C^2*‖f x‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)) _) (by norm_num)
    calc
      _ ≤ (2*(‖deriv f x‖^2+C^2*‖f x‖^2))*C :=
        mul_le_mul (H.trans Hb) (hC' x hx).1 (g.jacPos x).le (by positivity)
      _ = _ := by ring
  have hL : vbL2 (vbPush g f)≤K*vbL2 f :=
    hL2.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [pow_nonneg hCp.le 3]) (vb_L2_nonneg f))
  have hH : vbL2 (vbPush g f)+vbL2 (deriv (vbPush g f))≤K*(vbL2 f+vbL2 (deriv f)) := by
    have hc3 : 2*C≤3*C^3 := by nlinarith only [hC,mul_le_mul_of_nonneg_left hC (sq_nonneg C),mul_le_mul_of_nonneg_left hC hCp.le]
    calc
      _ ≤ C^3*vbL2 f+2*C*(vbL2 (deriv f)+C^2*vbL2 f) := add_le_add hL2 hD
      _ = K*vbL2 f+2*C*vbL2 (deriv f) := by dsimp [K]; ring
      _ ≤ _ := by rw [mul_add]; exact add_le_add_left (mul_le_mul_of_nonneg_right hc3 (vb_L2_nonneg _)) _
  constructor
  · rw [vb_parseval_ennreal ht.continuous htp,vb_parseval_ennreal hs.continuous hp,←ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal hL
  · rw [vb_H1_parseval ht htp,vb_H1_parseval hs hp,←ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal hH

#print axioms vb_push_energy
end VirasoroFull
