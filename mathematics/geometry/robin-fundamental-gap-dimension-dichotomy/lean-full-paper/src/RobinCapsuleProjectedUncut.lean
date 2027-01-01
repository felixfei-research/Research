import RobinCapsuleProjectedBoundary
import RobinCapsuleCrossChart
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2000000
theorem cap_endpoints_closure (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {y:CrossSection d} (hy:y∈ball 0 1):
    capCrossPull d ε (D/2-ε+ε*halfHeight y,y)∈closure (actualCapsule d D ε) ∧
    capCrossPull d ε (-(D/2-ε+ε*halfHeight y),y)∈closure (actualCapsule d D ε) := by
  let a:=D/2-ε
  let r:=ε*halfHeight y
  have ht:‖y‖<1:=by simpa [mem_ball,dist_zero_right] using hy
  have hh:halfHeight y^2=1-‖y‖^2:=Real.sq_sqrt (by nlinarith [norm_nonneg y])
  have hA:0<a:=by dsimp [a];linarith
  have H (x t:ℝ) (h:t∈Icc (-a) a) (he:(x-t)^2=r^2):
      capCrossPull d ε (x,y)∈closure (actualCapsule d D ε):=by
    apply closure_mono (capsule_ball_in d h)
    rw [closure_ball _ hε.ne',mem_closedBall,dist_eq_norm]
    have E:=capsule_axis_distance_sq d (capCrossPull d ε (x,y)) t
    have hX:capsuleAxial d (capCrossPull d ε (x,y))=x:=by unfold capCrossPull capsuleAxial;rw [MeasurableEquiv.apply_symm_apply]
    have hY:capsuleCross d (capCrossPull d ε (x,y))=ε•y:=by unfold capCrossPull capsuleCross;rw [MeasurableEquiv.apply_symm_apply]
    rw [hX,hY,norm_smul,Real.norm_eq_abs,abs_of_pos hε,he] at E
    have hR:r^2=ε^2*(1-‖y‖^2):=by unfold r;rw [mul_pow,hh]
    rw [hR] at E
    have E':‖capCrossPull d ε (x,y)-onAxis d t‖^2=ε^2:=E.trans (by ring)
    exact (sq_le_sq₀ (norm_nonneg _) hε.le).1 E'.le
  exact ⟨H (a+r) a ⟨by linarith,le_rfl⟩ (by ring),H (-(a+r)) (-a) ⟨le_rfl,by linarith⟩ (by ring)⟩
theorem cap_projected_boundary (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2)
    {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    (∫ z,(capsuleNormal d D ε z 0)^2*f z ∂surfaceMeasure (capsuleActualCentered d D ε hε hD))=
      ε^(d+1)*(∫ y in ball (0:CrossSection d) 1,halfHeight y*
        (f (capCrossPull d ε (D/2-ε+ε*halfHeight y,y))+f (capCrossPull d ε (-(D/2-ε+ε*halfHeight y),y)))) := by
  let K:=capsuleActualCentered d D ε hε hD
  obtain ⟨g,hg,hgc,hEq,-⟩:=compact_smooth_neighborhood K.region f hf
  have H:=cap_projected_boundary_compact d hε hD hg hgc
  have L:(∫ z,(capsuleNormal d D ε z 0)^2*g z ∂surfaceMeasure K)=∫ z,(capsuleNormal d D ε z 0)^2*f z ∂surfaceMeasure K:=by
    apply integral_congr_ae
    filter_upwards [radial_surface_supported K] with z hz
    rw [(hEq z (frontier_subset_closure hz)).eq_of_nhds]
  rw [L] at H
  rw [H]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  have hE:=cap_endpoints_closure d hε hD hy
  rw [(hEq _ hE.1).eq_of_nhds,(hEq _ hE.2).eq_of_nhds]
#print axioms cap_endpoints_closure
#print axioms cap_projected_boundary
end RobinFull
