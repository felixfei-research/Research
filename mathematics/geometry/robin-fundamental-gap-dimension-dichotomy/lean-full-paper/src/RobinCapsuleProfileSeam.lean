import RobinCapsuleProfileStrip
import RobinCapsuleAxialTraceBounds
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2300000
theorem cap_strip_seam_bound (d:ℕ) {a δ:ℝ} (ha:0<a) (hδ:0<δ)
    {G H:ℝ×CrossSection d→ℝ} (hG:Continuous G) (hH:Continuous H)
    (hS:∀ y,ContDiff ℝ 1 (fun x=>G (x,y))) (hD:∀ x y,deriv (fun t=>G (t,y)) x=H (x,y)):
    (∫ y in ball (0:CrossSection d) 1,G (-a,y)^2+G (a,y)^2)≤
      (1/a+1/δ)*(∫ p,G p^2 ∂capStripMeasure d a)+δ*(∫ p,H p^2 ∂capStripMeasure d a) := by
  have hI:=cap_strip_integrable d a (hG.pow 2)
  have hJ:=cap_strip_integrable d a (hH.pow 2)
  have hC:Continuous (fun y:CrossSection d=>G (-a,y)^2+G (a,y)^2):=((hG.comp (continuous_const.prodMk continuous_id)).pow 2).add ((hG.comp (continuous_const.prodMk continuous_id)).pow 2)
  have hK:IntegrableOn (fun y:CrossSection d=>G (-a,y)^2+G (a,y)^2) (ball 0 1) volume:= (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:CrossSection d) 1) hC.continuousOn).mono_set ball_subset_closedBall
  unfold capStripMeasure
  rw [integral_prod_symm _ hI,integral_prod_symm _ hJ,←integral_const_mul,←integral_const_mul,←integral_add (hI.integral_prod_right.const_mul _) (hJ.integral_prod_right.const_mul _)]
  apply integral_mono_ae hK ((hI.integral_prod_right.const_mul _).add (hJ.integral_prod_right.const_mul _))
  exact ae_of_all _ fun y=>by
    have H:=cap_axial_trace_sq_bound (show -a<a by linarith) hδ (hS y)
    simp_rw [hD] at H
    rw [show 2/(a- -a)=1/a by field_simp [ha.ne'];ring] at H
    exact H
theorem cap_strip_remainder_seam (d:ℕ) {a δ:ℝ} (ha:0<a) (hδ:0<δ) (ε:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ y in ball (0:CrossSection d) 1,(capStripRemainder d ε f (-a,y))^2+(capStripRemainder d ε f (a,y))^2)≤
      (1/a+1/δ)*(∫ p,(capStripRemainder d ε f p)^2 ∂capStripMeasure d a)+δ*(∫ p,(capAxialRemainderDeriv d ε f p)^2 ∂capStripMeasure d a) := by
  have hC:=cap_strip_remainder_continuous d ε hf
  apply cap_strip_seam_bound d ha hδ hC.1 hC.2
  · intro y
    exact (hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))).sub (cap_cross_mean_contDiff d ε hf)
  · intro x y
    unfold capStripRemainder capAxialRemainderDeriv
    change deriv ((fun t=>f (capAxialChart (ε•y) t))-capCrossMean d ε f) x=_
    rw [deriv_sub (by exact (hf.comp ((cap_axial_chart_smooth (ε•y)).of_le (by simp))).differentiable (by simp) x)
      ((cap_cross_mean_contDiff d ε hf).differentiable (by simp) x)]
    rw [cap_axial_chart_deriv (ε•y) hf]
    rfl
#print axioms cap_strip_seam_bound
#print axioms cap_strip_remainder_seam
end RobinFull
