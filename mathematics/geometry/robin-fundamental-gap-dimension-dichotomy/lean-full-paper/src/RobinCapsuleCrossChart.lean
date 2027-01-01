import RobinCapsuleAxialLine
import RobinAxialChart
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1300000
theorem cap_cross_chart_apply (d:ℕ) (ε x:ℝ) (y:CrossSection d):
    capCrossPull d ε (x,y)=axialJoin d x (ε•y) := (axial_join_eq d x (ε•y)).symm
theorem cap_cross_chart_smooth (d:ℕ) (ε x:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    ContDiff ℝ 1 (fun y:CrossSection d=>f (capCrossPull d ε (x,y))) := by
  simp_rw [cap_cross_chart_apply]
  exact (axial_slice_smooth d hf x).comp (contDiff_const.smul contDiff_id)
theorem cap_cross_chart_partial (d:ℕ) (ε x:ℝ) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f) (y:CrossSection d) (i:Fin (d+1)):
    bulkPartial i (fun z=>f (capCrossPull d ε (x,z))) y=ε*bulkPartial i.succ f (capCrossPull d ε (x,y)) := by
  simp_rw [cap_cross_chart_apply]
  let g:=fun z:CrossSection d=>f (axialJoin d x z)
  let T:CrossSection d→L[ℝ] CrossSection d:=ε•ContinuousLinearMap.id ℝ _
  have H:fderiv ℝ (fun z=>g (ε•z)) y=(fderiv ℝ g (ε•y)).comp T:=by
    exact (((axial_slice_smooth d hf x).differentiable (by simp) _).hasFDerivAt.comp y T.hasFDerivAt).fderiv
  change bulkPartial i (fun z=>g (ε•z)) y=_
  unfold bulkPartial
  rw [H,ContinuousLinearMap.comp_apply]
  change fderiv ℝ g (ε•y) (ε•EuclideanSpace.single i 1)=_
  rw [map_smul,smul_eq_mul]
  congr 1
  exact axial_slice_partial d hf x (ε•y) i
#print axioms cap_cross_chart_apply
#print axioms cap_cross_chart_smooth
#print axioms cap_cross_chart_partial
end RobinFull
