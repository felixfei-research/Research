import RobinCapsuleProfileStrip
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2300000
theorem cap_strip_remainder_bound (d:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ (a ε:ℝ) (f:Ambient d→ℝ),ContDiff ℝ 1 f→
    (∫ p,(capStripRemainder d ε f p)^2 ∂capStripMeasure d a)≤
      C*ε^2*(∫ p,∑ i:Fin (d+1),(bulkPartial i.succ f (capCrossPull d ε p))^2 ∂capStripMeasure d a) := by
  obtain ⟨C,hC,hP⟩:=cap_cross_poincare d
  refine ⟨C,hC,?_⟩
  intro a ε f hf
  let G:=fun p:ℝ×CrossSection d=>∑ i:Fin (d+1),(bulkPartial i.succ f (capCrossPull d ε p))^2
  have hG:Continuous G:=continuous_finset_sum _ fun i hi=>((partial_continuous hf i.succ).comp (cap_cross_pull_continuous d ε)).pow 2
  have hI:=cap_strip_integrable d a ((cap_strip_remainder_continuous d ε hf).1.pow 2)
  have hJ:=cap_strip_integrable d a hG
  unfold capStripMeasure
  rw [integral_prod _ hI,integral_prod _ hJ,←integral_const_mul]
  apply integral_mono_ae hI.integral_prod_left (hJ.integral_prod_left.const_mul _)
  exact ae_of_all _ fun x=>by
    have H:=hP ε x f hf
    have E:(∫ y in ball (0:CrossSection d) 1,G (x,y))=∑ i:Fin (d+1),∫ y in ball (0:CrossSection d) 1,(bulkPartial i.succ f (capCrossPull d ε (x,y)))^2:=by
      unfold G
      rw [integral_finset_sum]
      intro i hi
      exact (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:CrossSection d) 1)
        (((partial_continuous hf i.succ).comp ((cap_cross_pull_continuous d ε).comp (continuous_const.prodMk continuous_id))).pow 2).continuousOn).mono_set ball_subset_closedBall
    change (∫ y in ball (0:CrossSection d) 1,(capStripRemainder d ε f (x,y))^2)≤C*ε^2*(∫ y in ball (0:CrossSection d) 1,G (x,y))
    rw [E]
    exact H
theorem cap_strip_axial_remainder_bound (d:ℕ) (a ε:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ p,(capAxialRemainderDeriv d ε f p)^2 ∂capStripMeasure d a)≤
      ∫ p,(bulkPartial 0 f (capCrossPull d ε p))^2 ∂capStripMeasure d a := by
  have H:=cap_strip_profile_axial d a ε hf
  linarith [mul_nonneg (cap_cross_volume_pos d).le (integral_nonneg (μ:=volume.restrict (Ioo (-a) a)) (f:=fun x=>(deriv (capCrossMean d ε f) x)^2) (fun _=>sq_nonneg _))]
#print axioms cap_strip_remainder_bound
#print axioms cap_strip_axial_remainder_bound
end RobinFull
