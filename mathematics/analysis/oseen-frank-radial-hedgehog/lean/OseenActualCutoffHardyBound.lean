import OseenActualL2Dominated
open MeasureTheory Filter Set
noncomputable section
namespace OseenStability
open OseenRecovery
theorem cutoffC3 (n:ℕ):ContDiff ℝ 3 (cutoff n) := by
  unfold cutoff
  exact contDiff_const.sub (originBump.contDiff.comp (by fun_prop))

theorem cutoffNearZero (n:ℕ):nearZero (cutoff n) := by
  filter_upwards [Metric.ball_mem_nhds (0:V) (inv_pos.mpr (scalePos n))] with y hy
  have hh:‖y‖<(cutoffScale n)⁻¹:=by simpa [Metric.mem_ball,dist_zero_right] using hy
  have hb:originBump (cutoffScale n • y)=1 := by
    apply originBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (scalePos n)]
    change cutoffScale n*‖y‖≤1
    exact (mul_le_mul_of_nonneg_left hh.le (scalePos n).le).trans_eq (mul_inv_cancel₀ (scalePos n).ne')
  simp [cutoff,hb]

theorem cutoff_hardy_bound (v:V) :
    ∃ C≥0,∀ n (x:V),x≠0→|fderiv ℝ (cutoff n) x v|≤C/radius x := by
  have hD:Continuous (fun y=>fderiv ℝ originBump y v):=(originBump.contDiff (n:=1)).continuous_fderiv (by norm_num) |>.clm_apply continuous_const
  have hc:HasCompactSupport (fun y=>fderiv ℝ originBump y v):=(originBump.hasCompactSupport.fderiv ℝ).comp_left (g:=fun L:V→L[ℝ]ℝ=>L v) rfl
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuous hD
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0)
  refine ⟨4*M,by positivity,?_⟩
  intro n x hx
  have hr:=radius_pos x hx
  rw [cutoffDerivative,abs_mul,abs_neg,abs_of_pos (scalePos n)]
  by_cases hlarge:2<‖cutoffScale n • x‖
  · rw [bumpDerivativeZero _ _ hlarge,abs_zero,mul_zero]
    positivity
  · have hsmall:cutoffScale n*‖x‖≤2:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (scalePos n)] at hlarge
      exact le_of_not_gt hlarge
    have hrnorm:radius x≤2*‖x‖ := by
      have hsq:radius x^2≤3*‖x‖^2:=radiusSqNormBound x
      nlinarith only [hsq,norm_nonneg x,hr.le,sq_nonneg ‖x‖]
    have hs : cutoffScale n*radius x≤4 := by
      have hh:=mul_le_mul_of_nonneg_left hrnorm (scalePos n).le
      nlinarith only [hh,hsmall]
    have hh := hM (cutoffScale n • x)
    rw [Real.norm_eq_abs] at hh
    calc
      _ ≤ cutoffScale n*M:=mul_le_mul_of_nonneg_left hh (scalePos n).le
      _ ≤ 4*M/radius x := by
        apply (le_div_iff₀ hr).2
        nlinarith only [mul_le_mul_of_nonneg_right hs hM0]
#print axioms cutoff_hardy_bound
end OseenStability
