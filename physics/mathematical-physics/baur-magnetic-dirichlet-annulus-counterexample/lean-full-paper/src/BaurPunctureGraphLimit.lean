import BaurPunctureGraphDensity
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurPunctureError (n:ℕ) (f:ℂ→ℂ) (v:ℂ) (z:ℂ):ℂ:=
  (-Complex.I*(fderiv ℝ (baurLogCutoff (baurPunctureTime n)) z v:ℂ))*f z

theorem baur_puncture_error_memLp {f:ℂ→ℂ} (hf:Continuous f) (hc:HasCompactSupport f) (n:ℕ) (v:ℂ):
    MemLp (baurPunctureError n f v) 2 volume := by
  have hD:Continuous (fun z:ℂ=>fderiv ℝ (baurLogCutoff (baurPunctureTime n)) z v) :=
    ((baur_log_cutoff_smooth (baur_puncture_time_pos n)).continuous_fderiv
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))).clm_apply continuous_const
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp hD)).mul hf).memLp_of_hasCompactSupport hc.mul_left

theorem baur_puncture_error_Tendsto {f:ℂ→ℂ} (hf:Continuous f) (hc:HasCompactSupport f) (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurPunctureError n f v)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hb⟩:=baur_transition_deriv_bounded
  obtain ⟨C,hC⟩:=hc.exists_bound_of_continuous hf
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0)
  have hMem(n:ℕ):MemLp (baurPunctureError n f v) 2 volume := baur_puncture_error_memLp hf hc n v
  have hBound(n:ℕ):(∫ z:ℂ,‖baurPunctureError n f v z‖^2)≤
      C^2*(2*Real.pi*(M*‖v‖)^2/baurPunctureTime n) := by
    have hD:Continuous (fun z:ℂ=>fderiv ℝ (baurLogCutoff (baurPunctureTime n)) z v) :=
      ((baur_log_cutoff_smooth (baur_puncture_time_pos n)).continuous_fderiv
        (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))).clm_apply continuous_const
    have hDi : Integrable (fun z:ℂ=>(fderiv ℝ (baurLogCutoff (baurPunctureTime n)) z v)^2) := by
      simp only [pow_two]
      exact (hD.mul hD).integrable_of_hasCompactSupport (baur_log_deriv_compact (baur_puncture_time_pos n) v).mul_left
    have H : (∫ z:ℂ,‖baurPunctureError n f v z‖^2)≤
        ∫ z:ℂ,C^2*(fderiv ℝ (baurLogCutoff (baurPunctureTime n)) z v)^2 := by
      apply integral_mono ((hMem n).integrable_norm_pow (p:=2) (by norm_num)) (hDi.const_mul _)
      intro z
      unfold baurPunctureError
      dsimp only
      rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC z) _) (sq_nonneg _)
    rw [integral_const_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_left (baur_log_cutoff_deriv_integral (baur_puncture_time_pos n) hM hb v) (sq_nonneg _))
  have hlim : Tendsto (fun n=>C^2*(2*Real.pi*(M*‖v‖)^2/baurPunctureTime n)) atTop (𝓝 0) := by
    have H:=tendsto_inv_atTop_zero.comp baur_puncture_time_tendsto
    have T:=tendsto_const_nhds (x:=C^2) |>.mul (tendsto_const_nhds (x:=2*Real.pi*(M*‖v‖)^2) |>.mul H)
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using T
  have H:Tendsto (fun n=>∫ z:ℂ,‖baurPunctureError n f v z‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n=>integral_nonneg (fun _=>sq_nonneg _)) hBound
  have T:=baur_plane_Lp_tendsto_square (f:=0) hMem (MemLp.zero) (by simpa using H)
  have h0:baurPlaneToLp (0:ℂ→ℂ)=0 := by
    unfold baurPlaneToLp
    rw [dif_pos MemLp.zero,MemLp.toLp_zero]
  rwa [h0] at T

theorem baur_mag_puncture_component_limit {f:ℂ→ℂ} (hf:ContDiff ℝ (↑(⊤:ℕ∞)) f)
    (hc:HasCompactSupport f) (B:ℝ) (v:ℂ):
    Tendsto (fun n=>baurPlaneToLp (baurMagD B (baurPunctured n f) v)) atTop
      (𝓝 (baurPlaneToLp (baurMagD B f v))) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hD:=baur_mag_D_memLp hf2 hc B v
  have H:= (baur_punctured_L2_tendsto hD).add (baur_puncture_error_Tendsto hf.continuous hc v)
  simp only [add_zero] at H
  convert H using 1
  funext n
  rw [show baurMagD B (baurPunctured n f) v=baurPunctured n (baurMagD B f v)+baurPunctureError n f v from
    funext (fun z=>baur_punctured_magD (hf2.differentiable (by norm_num)) B n z v)]
  exact baur_plane_ToLp_add (baur_punctured_memLp hD n) (baur_puncture_error_memLp hf.continuous hc n v)

theorem baur_mag_puncture_graph_limit {f:ℂ→ℂ} (hf:ContDiff ℝ (↑(⊤:ℕ∞)) f)
    (hc:HasCompactSupport f) (B:ℝ):
    Tendsto (fun n=>baurMagGraph B (baurPunctured n f)) atTop (𝓝 (baurMagGraph B f)) :=
  (baur_punctured_L2_tendsto (hf.continuous.memLp_of_hasCompactSupport hc)).prodMk_nhds
    ((baur_mag_puncture_component_limit hf hc B 1).prodMk_nhds (baur_mag_puncture_component_limit hf hc B Complex.I))

#print axioms baur_puncture_error_Tendsto
#print axioms baur_mag_puncture_graph_limit
end BaurAnnulus
