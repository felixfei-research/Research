import RobinAffineRoofLimit
import RobinMovingFrequency
noncomputable section
open Set Filter Real
open scoped Topology
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1100000
theorem moving_frequency_finite_limit {p H:ℕ→ℝ} {q:ℝ}
    (hp:Tendsto p atTop (𝓝 q)) (hH:Tendsto H atTop (𝓝 1)) :
    Tendsto (fun n=>movingFrequency (p n) (H n)) atTop (𝓝 (2*evenRoot (q/2))) := by
  have h:=even_root_continuous_all.continuousAt.tendsto.comp ((hp.mul hH).div_const 2)
  have H':Tendsto (fun n=>2*evenRoot (p n*H n/2)/(H n)) atTop (𝓝 (2*evenRoot (q*1/2)/1)):=
    (h.const_mul 2).div hH one_ne_zero
  simpa [movingFrequency] using H'
theorem moving_frequency_infty_limit {p H:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (hH:Tendsto H atTop (𝓝 1)) :
    Tendsto (fun n=>movingFrequency (p n) (H n)) atTop (𝓝 π) := by
  have h:Tendsto (fun n=>p n*H n/2) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hp.eventually_ge_atTop (max 0 (4*b)),
      hH.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with n hn hn'
    have h0:0≤p n:=(le_max_left _ _).trans hn
    have h1:=mul_le_mul_of_nonneg_left hn'.le h0
    have h2:4*b≤p n:=(le_max_right _ _).trans hn
    linarith only [h1,h2]
  have H':Tendsto (fun n=>2*evenRoot (p n*H n/2)/(H n)) atTop (𝓝 (2*(π/2)/1)):=
    ((even_root_tendsto_pi_half.comp h).const_mul 2).div hH one_ne_zero
  convert H' using 1 <;> simp [movingFrequency] <;> ring
theorem finite_frequency_bound {q:ℝ} (hq:0≤q) : 0≤2*evenRoot (q/2) ∧ 2*evenRoot (q/2)≤π := by
  by_cases h:q=0
  · subst q;simp [evenRoot,pi_nonneg]
  · have H:=(evenRoot_pos_spec (show 0<q/2 by positivity)).1
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
theorem strip_mode_positive {a b k x y:ℝ} (hk:0≤k) (hk':k≤π)
    (hy:a*x+b<y) (hy':y<a*x+b+1) :
    0<cos (k*(y-(a*x+b+1/2))) := by
  have hAbs:|y-(a*x+b+1/2)|<1/2:=abs_lt.mpr ⟨by linarith,by linarith⟩
  apply Real.cos_pos_of_mem_Ioo
  have H:|k*(y-(a*x+b+1/2))|<π/2:=by
    rw [abs_mul,abs_of_nonneg hk]
    have h1:=mul_le_mul_of_nonneg_right hk' (abs_nonneg (y-(a*x+b+1/2)))
    have h2:=mul_lt_mul_of_pos_left hAbs pi_pos
    linarith
  exact abs_lt.mp H
#print axioms moving_frequency_finite_limit
#print axioms moving_frequency_infty_limit
#print axioms finite_frequency_bound
#print axioms strip_mode_positive
end RobinFull
